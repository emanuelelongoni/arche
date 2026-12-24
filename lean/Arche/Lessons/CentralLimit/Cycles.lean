import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.CltReplacement
import Arche.Lessons.CentralLimit.Lindeberg

open MeasureTheory ProbabilityTheory Filter Topology Finset Equiv
open Arche.Lessons.LimitTheorems
noncomputable section
namespace Arche.Lessons.CentralLimit.Cycles

/-- The number of cycles: the classes of "lie on one cycle". A fixed point is a class. -/
def cycles {α : Type*} (σ : Perm α) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid σ))

/-- The same number by Mathlib's cycle type, which leaves the fixed points out. -/
theorem cycles_eq {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycles σ = σ.cycleType.card + Fintype.card (Function.fixedPoints σ) := by
  let f (x : α) : σ.cycleFactorsFinset ⊕ Function.fixedPoints σ :=
    if h : σ x = x then .inr ⟨x,h⟩ else
      .inl ⟨σ.cycleOf x,Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Perm.mem_supportFinset_iff.mpr h)⟩
  have wd (x y : α) : σ.SameCycle x y ↔ f x = f y := by
    unfold f
    by_cases hx : σ x = x <;> by_cases hy : σ y = y
    · simp only [hx,hy,dite_true,Sum.inr.injEq]
      refine ⟨fun h => Subtype.ext (h.eq_of_left hx),fun h => ?_⟩
      have h : x = y := congrArg Subtype.val h
      exact h ▸ .refl _ _
    · simp only [hx,hy,dite_true,dite_false,reduceCtorEq,iff_false]
      exact fun h => hy (h.apply_eq_self_iff.mp hx)
    · simp only [hx,hy,dite_true,dite_false,reduceCtorEq,iff_false]
      exact fun h => hx (h.apply_eq_self_iff.mpr hy)
    · simp only [hx,hy,dite_false,Sum.inl.injEq,Subtype.mk.injEq]
      exact Perm.sameCycle_iff_cycleOf_eq_of_mem_supportFinset
        (Perm.mem_supportFinset_iff.mpr hx) (Perm.mem_supportFinset_iff.mpr hy)
  have b : Function.Bijective (Quotient.lift (s := Perm.SameCycle.setoid σ) f
      fun x y h => (wd x y).mp h) := by
    constructor
    · intro a b
      induction a, b using Quotient.inductionOn₂ with
      | _ x y => exact fun h => Quotient.sound ((wd x y).mpr h)
    · rintro (⟨c,hc⟩|⟨x,hx⟩)
      · obtain ⟨x,hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
        refine ⟨Quotient.mk _ x,?_⟩
        have hs := Perm.mem_cycleFactorsFinset_supportFinset_le hc hx
        change f x = _
        simp only [f,Perm.mem_supportFinset_iff.mp hs,dite_false]
        congr 2
        exact (Perm.cycle_is_cycleOf hx hc).symm
      · refine ⟨Quotient.mk _ x,?_⟩
        change f x = _
        simp only [f,show σ x = x from hx,dite_true]
  rw [cycles,Nat.card_congr (Equiv.ofBijective _ b),Nat.card_sum,Perm.cycleType_def]
  simp

/-! Step 1: from a permutation `e` of `n` numbers to one of `n + 1`. The new number is `0`; it is a
fixed point (`p = 0`) or is inserted into a cycle next to the number `p`. -/

section insertion
variable {n : ℕ} (e : Perm (Fin n))

abbrev ins (p : Fin (n+1)) (e : Perm (Fin n)) : Perm (Fin (n+1)) := Perm.decomposeFin.symm (p,e)

/-- If one step stays in a class, then so does the whole cycle. -/
lemma along {α β : Type*} {σ : Perm α} {τ : Perm β} (r : α → β)
    (h : ∀ x, τ.SameCycle (r (σ x)) (r x)) {x y : α} (hxy : σ.SameCycle x y) :
    τ.SameCycle (r x) (r y) := by
  obtain ⟨i,rfl⟩ := hxy
  induction i using Int.induction_on with
  | zero => simp [Perm.SameCycle.refl]
  | succ i ih =>
    have := h ((σ^(i:ℤ)) x)
    rw [← Perm.mul_apply,← zpow_one_add,add_comm] at this
    exact ih.trans this.symm
  | pred i ih =>
    have := h ((σ^(-(i:ℤ)-1)) x)
    rw [← Perm.mul_apply,← zpow_one_add,add_sub_cancel] at this
    exact ih.trans this

lemma insertFixed : cycles (ins 0 e) = cycles e + 1 := by
  have s (x : Fin n) : ins 0 e x.succ = (e x).succ := by simp [ins]
  have z : ins 0 e 0 = 0 := by simp [ins]
  let r (x : Fin (n+1)) : Option (Quotient (Perm.SameCycle.setoid e)) :=
    Fin.cases none (fun x => some (Quotient.mk _ x)) x
  have up {x y : Fin n} (h : e.SameCycle x y) : (ins 0 e).SameCycle x.succ y.succ :=
    along Fin.succ (fun x => by rw [← s]; exact (Perm.SameCycle.refl _ _).apply_left) h
  have wd {x y : Fin (n+1)} (h : (ins 0 e).SameCycle x y) : r x = r y := by
    have step (x) : r (ins 0 e x) = r x := by
      refine Fin.cases ?_ (fun x => ?_) x
      · rw [z]
      · rw [s]
        exact congrArg some (Quotient.sound ((Perm.SameCycle.refl e x).apply_left))
    have := along (σ := ins 0 e) (τ := (1 : Perm (Option _))) r
      (fun x => by rw [step]) h
    exact Perm.sameCycle_one.mp this
  have b : Function.Bijective (Quotient.lift (s := Perm.SameCycle.setoid (ins 0 e)) r
      fun x y h => wd h) := by
    constructor
    · intro a b
      induction a, b using Quotient.inductionOn₂ with
      | _ x y =>
        refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y
        · exact fun _ => rfl
        · intro h; exact absurd h (by simp [r])
        · intro h; exact absurd h (by simp [r])
        · intro h
          have h : some (Quotient.mk (Perm.SameCycle.setoid e) x) = some (Quotient.mk _ y) := h
          exact Quotient.sound (up (Quotient.exact (Option.some.inj h)))
    · rintro (_|q)
      · exact ⟨Quotient.mk _ 0,rfl⟩
      · induction q using Quotient.inductionOn with
        | _ x => exact ⟨Quotient.mk _ x.succ,rfl⟩
  rw [cycles,Nat.card_congr (Equiv.ofBijective _ b),Finite.card_option]; rfl

lemma insertOld (p : Fin n) : cycles (ins p.succ e) = cycles e := by
  have z : ins p.succ e 0 = p.succ := by simp [ins]
  have s (x : Fin n) : ins p.succ e x.succ = if e x = p then 0 else (e x).succ := by
    rw [ins,Perm.decomposeFin_symm_apply_succ]
    split_ifs with h
    · rw [h,swap_apply_right]
    · exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h' => h (Fin.succ_injective _ h'))
  -- Take the new number out of its cycle.
  let r (x : Fin (n+1)) : Fin n := Fin.cases p (fun x => x) x
  have up {x y : Fin n} (h : e.SameCycle x y) : (ins p.succ e).SameCycle x.succ y.succ := by
    refine along Fin.succ (fun x => ?_) h
    have a : (ins p.succ e).SameCycle (ins p.succ e x.succ) x.succ :=
      (Perm.SameCycle.refl _ _).apply_left
    rw [s] at a
    split_ifs at a with h
    · rw [h,← z]; exact a.apply_left
    · exact a
  have down {x y : Fin (n+1)} (h : (ins p.succ e).SameCycle x y) : e.SameCycle (r x) (r y) := by
    refine along r (fun x => ?_) h
    refine Fin.cases ?_ (fun x => ?_) x
    · rw [z]; exact .refl _ _
    · have : r (ins p.succ e x.succ) = e x := by
        rw [s]; split_ifs with h
        · exact h.symm
        · rfl
      rw [this]; exact (Perm.SameCycle.refl e x).apply_left
  have b : Function.Bijective (Quotient.map (sa := Perm.SameCycle.setoid (ins p.succ e))
      (sb := Perm.SameCycle.setoid e) r fun x y h => down h) := by
    constructor
    · intro a b
      induction a, b using Quotient.inductionOn₂ with
      | _ x y =>
        intro h
        have h : e.SameCycle (r x) (r y) := Quotient.exact h
        have c (x : Fin (n+1)) : (ins p.succ e).SameCycle x (r x).succ := by
          refine Fin.cases ?_ (fun x => ?_) x
          · change (ins p.succ e).SameCycle 0 p.succ
            rw [← z]; exact (Perm.SameCycle.refl _ _).apply_right
          · exact .refl _ _
        exact Quotient.sound ((c x).trans ((up h).trans (c y).symm))
    · intro q
      induction q using Quotient.inductionOn with
      | _ x => exact ⟨Quotient.mk _ x.succ,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ b)

end insertion

/-- The share of the permutations whose number of cycles lies in `s`. -/
def u (n : ℕ) (s : Set ℕ) : ℝ := Nat.card {σ : Perm (Fin n) // cycles σ ∈ s} / n.factorial

/-- Step 1: the recursion for the number of cycles. -/
lemma recursion (n : ℕ) (s : Set ℕ) :
    u (n+1) s = 1/(n+1) * u n {j | j+1 ∈ s} + (1 - 1/(n+1)) * u n s := by
  let A (s : Set ℕ) := {σ : Perm (Fin n) // cycles σ ∈ s}
  have q : {σ : Perm (Fin (n+1)) // cycles σ ∈ s} ≃ A {j | j+1 ∈ s} ⊕ (Fin n × A s) :=
    calc {σ : Perm (Fin (n+1)) // cycles σ ∈ s}
        ≃ {q : Fin (n+1) × Perm (Fin n) // cycles (ins q.1 q.2) ∈ s} :=
          Perm.decomposeFin.subtypeEquiv fun σ => by simp [ins]
      _ ≃ (Σ p : Fin (n+1), {e : Perm (Fin n) // cycles (ins p e) ∈ s}) :=
          { toFun := fun q => ⟨q.1.1,q.1.2,q.2⟩
            invFun := fun q => ⟨(q.1,q.2.1),q.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      _ ≃ {e : Perm (Fin n) // cycles (ins 0 e) ∈ s} ⊕
            (Σ p : Fin n, {e : Perm (Fin n) // cycles (ins p.succ e) ∈ s}) :=
          { toFun := fun q => Fin.cases (motive := fun p =>
              {e : Perm (Fin n) // cycles (ins p e) ∈ s} → _) .inl (fun p e => .inr ⟨p,e⟩) q.1 q.2
            invFun := Sum.elim (fun e => ⟨0,e⟩) fun q => ⟨q.1.succ,q.2⟩
            left_inv := by rintro ⟨p,e⟩; refine Fin.cases ?_ (fun p => ?_) p e <;> intro e <;> rfl
            right_inv := by rintro (e|e) <;> rfl }
      _ ≃ A {j | j+1 ∈ s} ⊕ (Fin n × A s) :=
          (Equiv.sumCongr (Equiv.subtypeEquivRight fun e => by rw [insertFixed]; rfl)
            ((Equiv.sigmaCongrRight fun p => Equiv.subtypeEquivRight fun e => by
              rw [insertOld]).trans (Equiv.sigmaEquivProd _ _)))
  have c : Nat.card {σ : Perm (Fin (n+1)) // cycles σ ∈ s} =
      Nat.card (A {j | j+1 ∈ s}) + n * Nat.card (A s) := by
    rw [Nat.card_congr q,Nat.card_sum,Nat.card_prod,Nat.card_fin]
  have f : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold u
  rw [c,Nat.factorial_succ]
  push_cast
  field_simp
  ring

instance (n : ℕ) : MeasurableSpace (Perm (Fin n)) := ⊤

/-- The law of `C n`, the number of cycles of a permutation chosen with equal probabilities. -/
def law (n : ℕ) : Measure ℕ := (uniformOn (Set.univ : Set (Perm (Fin n)))).map cycles

instance (n : ℕ) : IsProbabilityMeasure (law n) :=
  ⟨by rw [law,Measure.map_apply measurable_from_top MeasurableSet.univ]; simp⟩

lemma law_real (n : ℕ) (s : Set ℕ) : (law n).real s = u n s := by
  have : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [law,Measure.real,Measure.map_apply measurable_from_top (Set.to_countable s).measurableSet,
    uniformOn_univ,ENNReal.toReal_div,Measure.count_apply MeasurableSpace.measurableSet_top]
  simp only [Fintype.card_perm,Fintype.card_fin,ENNReal.toReal_natCast,u]
  congr 1
  rw [Set.encard,ENat.card_eq_coe_natCard,ENat.toENNReal_coe,ENNReal.toReal_natCast]
  rfl

section sums
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {J : ℕ → Ω → ℕ} (mJ : ∀ i, Measurable (J i)) (ind : iIndepFun J P)
  (h01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1) (hp : ∀ i : ℕ, P.real {ω | J i ω = 1} = 1/((i:ℝ)+1))
include mJ ind h01 hp

/-- Step 1: the same recursion for the sums. -/
lemma sumRecursion (n : ℕ) (s : Set ℕ) :
    P.real {ω | ∑ i ∈ range (n+1), J i ω ∈ s} =
      1/((n:ℝ)+1) * P.real {ω | ∑ i ∈ range n, J i ω + 1 ∈ s} +
        (1 - 1/((n:ℝ)+1)) * P.real {ω | ∑ i ∈ range n, J i ω ∈ s} := by
  let K (ω : Ω) := ∑ i ∈ range n, J i ω
  have mK : Measurable K := by unfold K; fun_prop
  have hi : IndepFun K (J n) P := by
    have := ind.indepFun_finsetSum_of_notMem mJ (s := range n) (i := n) (by simp)
    rwa [show (∑ j ∈ range n, J j) = K by funext ω; simp [K]] at this
  have ms (t : Set ℕ) : MeasurableSet t := (Set.to_countable t).measurableSet
  have pr (t : Set ℕ) (c : ℕ) : P.real ({ω | K ω ∈ t} ∩ {ω | J n ω = c}) =
      P.real {ω | K ω ∈ t} * P.real {ω | J n ω = c} :=
    (congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul t {c} (ms _) (ms _))).trans
      ENNReal.toReal_mul
  have p0 : P.real {ω | J n ω = 0} = 1 - 1/((n:ℝ)+1) := by
    have c : P.real {ω | J n ω = 1}ᶜ = 1 - P.real {ω | J n ω = 1} :=
      probReal_compl_eq_one_sub (mJ n (ms {1}))
    rw [← hp n,← c]
    congr 1; ext ω
    rcases h01 n ω with h|h <;> simp [h]
  have e : {ω | ∑ i ∈ range (n+1), J i ω ∈ s} =
      ({ω | K ω ∈ {j | j+1 ∈ s}} ∩ {ω | J n ω = 1}) ∪ ({ω | K ω ∈ s} ∩ {ω | J n ω = 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq,sum_range_succ,Set.mem_union,Set.mem_inter_iff]
    change K ω + J n ω ∈ s ↔ _
    rcases h01 n ω with h|h <;> simp [h]
  have d : Disjoint ({ω | K ω ∈ {j | j+1 ∈ s}} ∩ {ω | J n ω = 1})
      ({ω | K ω ∈ s} ∩ {ω | J n ω = 0}) :=
    Set.disjoint_left.mpr fun ω h h' => by
      have a : J n ω = 1 := h.2
      have b : J n ω = 0 := h'.2
      omega
  rw [e,measureReal_union d ((mK (ms s)).inter (mJ n (ms {0}))),pr,pr,hp n,p0]
  change P.real {ω | K ω + 1 ∈ s} * _ + _ = _ * P.real {ω | K ω + 1 ∈ s} + _ * P.real {ω | K ω ∈ s}
  ring

/-- Step 1: part (a). -/
lemma partA (n : ℕ) : P.map (fun ω => ∑ i ∈ range n, J i ω) = law n := by
  have mK : Measurable (fun ω => ∑ i ∈ range n, J i ω) := by fun_prop
  have pr : IsProbabilityMeasure (P.map (fun ω => ∑ i ∈ range n, J i ω)) :=
    ⟨by rw [Measure.map_apply mK MeasurableSet.univ]; simp⟩
  have all (n : ℕ) : ∀ s : Set ℕ, P.real {ω | ∑ i ∈ range n, J i ω ∈ s} = u n s := by
    induction n with
    | zero =>
      intro s
      have c (σ : Perm (Fin 0)) : cycles σ = 0 := by
        have : IsEmpty (Quotient (Perm.SameCycle.setoid σ)) :=
          ⟨fun q => q.inductionOn fun x => x.elim0⟩
        exact Nat.card_of_isEmpty
      by_cases h : 0 ∈ s <;> simp [u,c,h]
    | succ n ih =>
      intro s
      rw [sumRecursion mJ ind h01 hp,recursion,ih s,← ih {j | j+1 ∈ s}]; rfl
  ext s hs
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (P.map _).real s = (law n).real s
  rw [law_real,← all,map_measureReal_apply mK hs]; rfl

end sums

/-- The mean and the variance of `K n`. -/
def H (n : ℕ) : ℝ := ∑ i ∈ range n, 1/((i:ℝ)+1)
def v (n : ℕ) : ℝ := ∑ i ∈ range n, (1/((i:ℝ)+1) - 1/((i:ℝ)+1)^2)

/-- Step 2: mean and variance are `ln n` up to bounded errors. -/
lemma sizes {n : ℕ} (hn : 1 ≤ n) :
    (0 ≤ H n - Real.log n ∧ H n - Real.log n ≤ 1) ∧ |v n - Real.log n| ≤ 2 := by
  have e : (harmonic n : ℝ) = H n := by simp [harmonic,H]
  have a := log_add_one_le_harmonic n
  have b := harmonic_le_one_add_log n
  rw [e] at a b
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have l : Real.log n ≤ Real.log ((n+1:ℕ):ℝ) := Real.log_le_log np (by push_cast; linarith)
  have s0 : 0 ≤ ∑ i ∈ range n, 1/((i:ℝ)+1)^2 := sum_nonneg fun i _ => by positivity
  have s2 (m : ℕ) : ∑ i ∈ range (m+1), 1/((i:ℝ)+1)^2 ≤ 2 - 1/((m:ℝ)+1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      have : 1/(((m+1:ℕ):ℝ)+1)^2 ≤ 1/((m:ℝ)+1) - 1/(((m+1:ℕ):ℝ)+1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t := s2 m
  have : 0 < 1/((m:ℝ)+1) := by positivity
  have ev : v (m+1) = H (m+1) - ∑ i ∈ range (m+1), 1/((i:ℝ)+1)^2 := by
    rw [v,sum_sub_distrib,H]
  rw [ev,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

lemma v_pos (n : ℕ) : 0 < v (n+2) := by
  have h (i : ℕ) : 0 ≤ 1/((i:ℝ)+1) - 1/((i:ℝ)+1)^2 := by
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => h i) (mem_range.mpr (by omega : 1 < n+2)))
  norm_num

lemma v_top : Tendsto v atTop atTop := by
  have l : Tendsto (fun n : ℕ => Real.log n + -2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_atTop_mono' atTop _ l
  filter_upwards [eventually_ge_atTop 1] with n hn
  linarith [(abs_le.mp (sizes hn).2).1]

section limit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {J : ℕ → Ω → ℕ} (mJ : ∀ i, Measurable (J i)) (ind : iIndepFun J P)
  (h01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1) (hp : ∀ i : ℕ, P.real {ω | J i ω = 1} = 1/((i:ℝ)+1))
include mJ ind h01 hp

/-- Step 3: Lindeberg's theorem for the centred and normalised summands. -/
lemma centredLimit : Weak.CdfConv (fun n => P.map (fun ω =>
    ((∑ i ∈ range (n+2), J i ω : ℕ) - H (n+2)) / √(v (n+2)))) (gaussianReal 0 1) := by
  let Y (i : ℕ) (ω : Ω) : ℝ := J i ω - 1/((i:ℝ)+1)
  have mY (i) : Measurable (Y i) := by unfold Y; fun_prop
  have bY (i ω) : |Y i ω| ≤ 1 := by
    have a : 0 < 1/((i:ℝ)+1) := by positivity
    have b : 1/((i:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    rw [abs_le]
    rcases h01 i ω with h|h <;> simp only [Y,h] <;> push_cast <;> constructor <;> linarith
  have iJ (i) : Integrable (fun ω => (J i ω : ℝ)) P :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
      rcases h01 i ω with h|h <;> simp [h])
  have EJ (i) : (∫ ω, (J i ω : ℝ) ∂P) = 1/((i:ℝ)+1) := by
    rw [← hp i,show (fun ω => (J i ω : ℝ)) = {ω | J i ω = 1}.indicator 1 by
      funext ω; rcases h01 i ω with h|h <;> simp [h]]
    exact integral_indicator_one (mJ i (measurableSet_singleton 1))
  have E0 (i) : (∫ ω, Y i ω ∂P) = 0 := by
    unfold Y; rw [integral_sub (iJ i) (integrable_const _),EJ]; simp
  have E2 (i) : (∫ ω, Y i ω^2 ∂P) = 1/((i:ℝ)+1) - 1/((i:ℝ)+1)^2 := by
    have e (ω) : Y i ω^2 = (1 - 2*(1/((i:ℝ)+1))) * J i ω + (1/((i:ℝ)+1))^2 := by
      rcases h01 i ω with h|h <;> simp only [Y,h] <;> push_cast <;> ring
    simp_rw [e]
    rw [integral_add ((iJ i).const_mul _) (integrable_const _),integral_const_mul,EJ]
    simp only [integral_const,probReal_univ,one_smul]
    rw [show 1/((i:ℝ)+1)^2 = (1/((i:ℝ)+1))^2 by rw [div_pow,one_pow]]
    ring
  let X (n : ℕ) (i : Fin (n+2)) (ω : Ω) := Y i.val ω / √(v (n+2))
  have r0 (n) : 0 < √(v (n+2)) := Real.sqrt_pos.mpr (v_pos n)
  have key := Lindeberg.lindeberg (Ω := fun _ => Ω) (P := fun _ => P) (m := fun n => n+2) (X := X)
    (fun n i => by unfold X; fun_prop)
    (fun n => (ind.precomp (g := fun i : Fin (n+2) => i.val) Fin.val_injective).comp
      (fun i x => ((x:ℝ) - 1/((i.val:ℝ)+1)) / √(v (n+2))) (fun i => measurable_of_countable _))
    (fun n i => by simp only [X]; rw [integral_div,E0,zero_div])
    (fun n i => by
      simp only [X,div_pow]
      refine (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => ?_)).div_const _
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (bY _ _))
    (fun n => by
      simp only [X,div_pow,Real.sq_sqrt (v_pos n).le]
      simp_rw [integral_div,E2]
      rw [← sum_div,Fin.sum_univ_eq_sum_range (fun i : ℕ => 1/((i:ℝ)+1) - 1/((i:ℝ)+1)^2) (n+2)]
      exact div_self (v_pos n).ne')
    (fun ε he => by
      apply tendsto_const_nhds.congr'
      have big := ((tendsto_add_atTop_iff_nat 2).mpr v_top).eventually_ge_atTop (1/ε^2)
      filter_upwards [big] with n hn
      symm
      apply sum_eq_zero
      intro i _
      have empty : {ω | ε < |X n i ω|} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro ω h
        have h : ε < |Y i.val ω / √(v (n+2))| := h
        rw [abs_div,abs_of_pos (r0 n),lt_div_iff₀ (r0 n)] at h
        have : 1/ε ≤ √(v (n+2)) := Real.le_sqrt_of_sq_le (by rw [div_pow,one_pow]; exact hn)
        rw [div_le_iff₀ he] at this
        linarith [bY i.val ω]
      simp [empty])
  convert key using 3 with n
  funext ω
  simp only [X]
  rw [← sum_div,Fin.sum_univ_eq_sum_range (fun i => Y i ω) (n+2)]
  simp only [Y,sum_sub_distrib,H]
  push_cast; rfl

omit [IsProbabilityMeasure P] mJ ind h01 hp in
/-- Step 4: distribution functions at points that converge. -/
lemma moving {μ : ℕ → Measure ℝ} (h : Weak.CdfConv μ (gaussianReal 0 1)) {x : ℕ → ℝ} {t : ℝ}
    (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun n => cdf (μ n) (x n)) atTop (𝓝 (cdf (gaussianReal 0 1) t)) := by
  have c := CltReplacement.normalContinuous
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨d,hd,near⟩ := Metric.continuousAt_iff.mp (c t) (r/2) (half_pos hr)
  have lo := near (x := t-d/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have hi := near (x := t+d/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  filter_upwards [Metric.tendsto_nhds.mp hx (d/2) (half_pos hd),
    Metric.tendsto_nhds.mp (h _ (c (t-d/2))) (r/2) (half_pos hr),
    Metric.tendsto_nhds.mp (h _ (c (t+d/2))) (r/2) (half_pos hr)] with n a l u
  rw [Real.dist_eq,abs_lt] at *
  have m1 := monotone_cdf (μ n) (show t-d/2 ≤ x n by linarith)
  have m2 := monotone_cdf (μ n) (show x n ≤ t+d/2 by linarith)
  constructor <;> linarith

/-- Step 4: the other normalisation. -/
lemma otherLimit : Weak.CdfConv (fun n => P.map (fun ω =>
    ((∑ i ∈ range n, J i ω : ℕ) - Real.log n) / √(Real.log n))) (gaussianReal 0 1) := by
  intro t _
  rw [← tendsto_add_atTop_iff_nat 2]
  let l (n : ℕ) := Real.log ((n+2:ℕ):ℝ)
  have l0 (n) : 0 < l n := Real.log_pos (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have vt : Tendsto (fun n => v (n+2)) atTop atTop := (tendsto_add_atTop_iff_nat 2).mpr v_top
  have q : Tendsto (fun n => l n / v (n+2)) atTop (𝓝 1) := by
    have z : Tendsto (fun n => (l n - v (n+2)) / v (n+2)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => 2 / v (n+2)) _ (tendsto_const_nhds.div_atTop vt)
      intro n
      rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (v_pos n).le,abs_sub_comm]
      exact div_le_div_of_nonneg_right (sizes (by omega)).2 (v_pos n).le
    have := z.add_const 1
    rw [zero_add] at this
    refine this.congr fun n => ?_
    have := (v_pos n).ne'
    field_simp; ring
  let x (n : ℕ) := (t * √(l n) + l n - H (n+2)) / √(v (n+2))
  have hx : Tendsto x atTop (𝓝 t) := by
    have z : Tendsto (fun n => (l n - H (n+2)) / √(v (n+2))) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => 1 / √(v (n+2))) _
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp vt))
      intro n
      rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm]
      have := (sizes (by omega : 1 ≤ n+2)).1
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [this.1],this.2⟩)
        (Real.sqrt_nonneg _)
    have := (q.sqrt.const_mul t).add z
    rw [Real.sqrt_one,mul_one,add_zero] at this
    refine this.congr fun n => ?_
    rw [Real.sqrt_div (l0 n).le]
    simp only [x]; ring
  refine (moving (centredLimit mJ ind h01 hp) hx).congr fun n => ?_
  have cdfm {T : Ω → ℝ} (mT : Measurable T) (a : ℝ) : cdf (P.map T) a = P.real {ω | T ω ≤ a} := by
    have : IsProbabilityMeasure (P.map T) :=
      ⟨by rw [Measure.map_apply mT MeasurableSet.univ]; simp⟩
    rw [cdf_eq_real,map_measureReal_apply mT measurableSet_Iic]; rfl
  rw [cdfm (by fun_prop),cdfm (by fun_prop)]
  congr 1
  ext ω
  have r1 : 0 < √(v (n+2)) := Real.sqrt_pos.mpr (v_pos n)
  have r2 : 0 < √(l n) := Real.sqrt_pos.mpr (l0 n)
  simp only [Set.mem_ofPred_eq,x]
  rw [div_le_div_iff_of_pos_right r1]
  change _ ↔ (_ - l n) / √(l n) ≤ t
  rw [div_le_iff₀ r2]
  constructor <;> intro h <;> linarith

end limit

/-- Independent `J_k` with the values `0` and `1` and `P(J_k = 1) = 1/k` exist. -/
lemma exists_signs : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (J : ℕ → Ω → ℕ),
    IsProbabilityMeasure P ∧ (∀ i, Measurable (J i)) ∧ iIndepFun J P ∧
    (∀ i ω, J i ω = 0 ∨ J i ω = 1) ∧ ∀ i : ℕ, P.real {ω | J i ω = 1} = 1/((i:ℝ)+1) := by
  let p (i : ℕ) : unitInterval := ⟨1/((i:ℝ)+1),by positivity,by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]⟩
  obtain ⟨Ω,m,P,B,mB,hB,iB,pP⟩ := exists_hasLaw_indepFun (fun _ : ℕ => Bool)
    (fun i => bernoulliMeasure true false (p i))
  let f (b : Bool) : ℕ := if b then 1 else 0
  have mf : Measurable f := measurable_of_countable _
  refine ⟨Ω,m,P,fun i => f ∘ B i,pP,fun i => mf.comp (mB i),iB.comp (fun _ => f) (fun _ => mf),
    fun i ω => ?_,fun i => ?_⟩
  · simp only [Function.comp_apply,f]; split_ifs <;> simp
  · have e : {ω | (f ∘ B i) ω = 1} = B i ⁻¹' {true} := by
      ext ω; simp [f]
    rw [e,← map_measureReal_apply (mB i) (measurableSet_singleton _),(hB i).map_eq,
      bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp [p]

/-- x.prob.central-limit.cycles.solution. Build the permutation one number at a time. The variable
`J i` here is `J_{i+1}` of the problem. -/
theorem solution :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ},
      (∀ i, Measurable (J i)) → iIndepFun J P → (∀ i ω, J i ω = 0 ∨ J i ω = 1) →
      (∀ i : ℕ, P.real {ω | J i ω = 1} = 1/((i:ℝ)+1)) →
      ∀ n, law n = P.map (fun ω => ∑ i ∈ range n, J i ω)) ∧
    Weak.CdfConv (fun n => (law n).map (fun c : ℕ => ((c:ℝ) - Real.log n) / √(Real.log n)))
      (gaussianReal 0 1) := by
  refine ⟨fun mJ ind h01 hp n => (partA mJ ind h01 hp n).symm,?_⟩
  obtain ⟨Ω,_,P,J,_,mJ,ind,h01,hp⟩ := exists_signs
  convert otherLimit mJ ind h01 hp using 2 with n
  rw [← partA mJ ind h01 hp n,Measure.map_map (measurable_of_countable _) (by fun_prop)]
  rfl

end Arche.Lessons.CentralLimit.Cycles
