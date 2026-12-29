import Arche.Lessons.Astra.FldFormulas4.Angles

/-! Label the roots in pentagon order, keep the translation to decreasing
real order visible, and determine the effect of every possible angle lift. -/

namespace Arche.Lessons.Astra.FldFormulas4.Symmetries

open Arche.Lessons.Astra.FldFormulas4.Shared
open Arche.Lessons.Astra.FldFormulas4.Chebyshev
open Arche.Lessons.Astra.FldFormulas4.Angles (base)
open Set hiding pi
open Complex
open Real (pi)

noncomputable section

abbrev Dot := Fin 5
abbrev Perm := Equiv.Perm Dot

def rank : Dot → Dot := ![0,2,4,3,1]
def realRoot (j : Dot) := Real.cos ((2*(j.val:ℝ)+1)*pi/10)
def atAngle (z : ℂ) (i : Dot) : ℂ := cos ((z + 2*(i.val:ℂ)*pi)/5)
def label := atAngle base

lemma order : StrictAnti realRoot := by
  intro i j h
  have ij : (i.val:ℝ) < j.val := by exact_mod_cast h
  have hj : (j.val:ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma realLabel (i : Dot) : label i = realRoot (rank i) := by
  rw [realRoot, ofReal_cos, label, base, atAngle]
  push_cast
  fin_cases i <;> norm_num [rank]
  all_goals first | (congr 1; ring1) | (rw [← cos_two_pi_sub]; congr 1; ring)

lemma distinct : Function.Injective label := by
  intro i j e
  rw [realLabel,realLabel] at e
  have r : Function.Injective rank := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  exact r (order.injective (ofReal_injective e))

lemma evaluate (z : ℂ) (i : Dot) : P (atAngle z i) = cos z := by
  rw [atAngle, five, mul_div_cancel₀ _ (by norm_num : (5:ℂ) ≠ 0),
    show 2 * (i.val:ℂ)*pi = i.val*(2*(pi:ℂ)) by ring, cos_add_nat_mul_two_pi]

lemma label_zero (i : Dot) : P (label i) = 0 := by
  rw [label, evaluate, base, cos_pi_div_two]

def rot (a : Dot) : Perm := Equiv.addLeft a
def mirror (a : Dot) : Perm := Equiv.subLeft a

def sigma := mirror 0
def tau := mirror (-1)

def action : Bool × Dot → Perm
  | (false,a) => rot a
  | (true,a) => mirror a

lemma different (a b : Dot) : rot a ≠ mirror b := by
  intro h
  have e : a+0 = b-0 := DFunLike.congr_fun h 0
  simp at e
  subst b
  have h1 : a+1 = a-1 := DFunLike.congr_fun h 1
  rw [sub_eq_add_neg] at h1
  exact (by decide : (1:Dot) ≠ -1) (add_left_cancel h1)

lemma ten : (range action).ncard = 10 := by
  have inj : Function.Injective action := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c
    · have e : i+0 = j+0 := DFunLike.congr_fun h 0
      rw [add_right_cancel e]
    · exact (different i j h).elim
    · exact (different j i h.symm).elim
    · have e : i-0 = j-0 := DFunLike.congr_fun h 0
      simp at e
      rw [e]
  rw [ncard_range_of_injective inj, Nat.card_eq_fintype_card]
  decide

def idx (k : ℤ) : Dot := ⟨(k%5).toNat, by omega⟩

lemma idx_add (k : ℤ) (i : Dot) : idx (k+i.val) = idx k + i := by
  ext
  rw [Fin.val_add]
  simp only [idx]
  omega

lemma idx_neg (k : ℤ) : idx (-k) = -idx k := by
  ext
  rw [Fin.val_neg]
  split <;> simp [idx, Fin.ext_iff] at * <;> omega

lemma periodic (k : ℤ) :
    cos ((base + 2*(k:ℂ)*pi)/5) = label (idx k) := by
  have q : (k:ℂ) = ((idx k).val:ℂ) + 5*((k / 5 : ℤ):ℂ) := by
    have e : k = ((idx k).val:ℤ) + 5*(k/5) := by simp only [idx]; omega
    exact_mod_cast e
  rw [label,atAngle, q, show (base + 2*(((idx k).val:ℂ) + 5*((k/5:ℤ):ℂ))*pi)/5 =
      (base + 2*((idx k).val:ℂ)*pi)/5 + ((k/5:ℤ):ℂ)*(2*pi) by ring,
    cos_add_int_mul_two_pi]

lemma translation (k : ℤ) (i : Dot) :
    atAngle (2*(k:ℂ)*pi+base) i = label (rot (idx k) i) := by
  change _ = label (idx k + i)
  rw [← idx_add, ← periodic, atAngle]
  push_cast
  congr 1
  ring

lemma reflection (k : ℤ) (i : Dot) :
    atAngle (2*(k:ℂ)*pi-base) i = label (mirror (idx (-k)) i) := by
  change _ = label (idx (-k) - i)
  have e : idx (-(k+i.val)) = idx (-k) - i := by
    rw [idx_neg, idx_add, idx_neg, neg_add, sub_eq_add_neg]
  rw [← e, ← periodic, atAngle, ← cos_neg ((2*(k:ℂ)*pi-base + 2*(i.val:ℂ)*pi)/5)]
  push_cast
  congr 1
  ring

def Acts (p : Path (0:ℂ) 0) (σ : Perm) :=
  (∀ t, safe (p t)) ∧ ∀ i, Trip P p (label i) (label (σ i))

lemma acts {p : Path (0:ℂ) 0} (hp : ∀ t, safe (p t)) {z : ℂ} (h : Trip cos p base z)
    (σ : Perm) (e : ∀ i, atAngle z i = label (σ i)) : Acts p σ := by
  refine ⟨hp, fun i => h.transform (φ := fun a => atAngle a i) ?_ (fun a => evaluate a i) rfl (e i)⟩
  unfold atAngle
  fun_prop

lemma unique {p : Path (0:ℂ) 0} {σ τ} (h : Acts p σ) (k : Acts p τ) : σ = τ := by
  have ex (i : Dot) : ∃ f, Branch P 0 (label i) f := by
    have hh := simple (t := 0) (by norm_num [safe]) (label_zero i)
    exact branch hh.1 hh.2 (label_zero i)
  choose f hf using ex
  have reg (t v) (e : P v = p t) := simple (h.1 t) e
  apply Equiv.ext
  intro i
  have a := (h.2 i).continues reg (hf i) (hf _)
  have b := (k.2 i).continues reg (hf i) (hf _)
  apply distinct
  rw [← (hf (σ i)).2.1, ← (hf (τ i)).2.1]
  exact (a.unique b).self_of_nhds

lemma upper {p : Path (0:ℂ) 0} {σ} (h : Acts p σ) : σ ∈ range action := by
  obtain ⟨z, hz⟩ := Angles.lift p
  obtain ⟨k, rfl|rfl⟩ := cos_eq_cos_iff.mp (hz.ends.1.trans hz.ends.2.symm)
  · exact ⟨(false, idx k), unique (acts h.1 hz _ (translation k)) h⟩
  · exact ⟨(true, idx (-k)), unique (acts h.1 hz _ (reflection k)) h⟩

lemma smallLoops {e : ℝ} (he : 0 < e) (h1 : e < 1) :
    Acts (Angles.plus e) sigma ∧ Acts (Angles.minus e) tau := by
  obtain ⟨a,b⟩ := Angles.reflected he h1
  obtain ⟨u,v⟩ := Angles.simple he h1
  refine ⟨acts u a _ (fun i => ?_), acts v b _ (fun i => ?_)⟩
  · simpa only [Int.cast_zero,mul_zero,zero_mul,zero_sub,neg_zero, sigma, show idx 0 = 0 by decide] using reflection 0 i
  · simpa only [Int.cast_one, mul_one, tau, show idx (-1) = -1 by decide] using reflection 1 i


lemma allLoops (p : Path (0:ℂ) 0) (hp : ∀ t, safe (p t)) : ∃! σ, Acts p σ := by
  obtain ⟨z, hz⟩ := Angles.lift p
  obtain ⟨k, rfl|rfl⟩ := cos_eq_cos_iff.mp (hz.ends.1.trans hz.ends.2.symm)
  · have a := acts hp hz _ (translation k)
    exact ⟨_, a, fun _ u => unique u a⟩
  · have a := acts hp hz _ (reflection k)
    exact ⟨_, a, fun _ u => unique u a⟩

lemma germs (p : Path (0:ℂ) 0) (hp : ∀ t, safe (p t)) (σ : Perm) :
    Acts p σ ↔ ∀ (i : Dot) (f g : ℂ → ℂ),
      Branch P 0 (label i) f → Branch P 0 (label (σ i)) g → Continues p f g := by
  have reg (t v) (e : P v = p t) := simple (hp t) e
  constructor
  · exact fun h i _ _ => (h.2 i).continues reg
  · intro h
    obtain ⟨τ,a,_⟩ := allLoops p hp
    have ex (i : Dot) : ∃ f, Branch P 0 (label i) f := by
      have hh := simple (t := 0) (by norm_num [safe]) (label_zero i)
      exact branch hh.1 hh.2 (label_zero i)
    choose f hf using ex
    have e : σ = τ := by
      apply Equiv.ext
      intro i
      have b := h i _ _ (hf i) (hf _)
      have d := (a.2 i).continues reg (hf i) (hf _)
      apply distinct
      rw [← (hf (σ i)).2.1, ← (hf (τ i)).2.1]
      exact (b.unique d).self_of_nhds
    rwa [e]

def monodromy : Subgroup Perm where
  carrier := {σ | ∃ p, Acts p σ}
  one_mem' := ⟨Path.refl 0, fun _ => by norm_num [safe], fun i =>
    ⟨Path.refl _, fun _ => label_zero i⟩⟩
  mul_mem' := by
    rintro σ τ ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨q.trans p, ?_, fun i => (hq.2 i).trans (hp.2 _)⟩
    intro s
    simp only [Path.trans_apply]
    split_ifs
    · exact hq.1 _
    · exact hp.1 _
  inv_mem' := by
    rintro σ ⟨p,hp⟩
    refine ⟨p.symm, fun t => hp.1 (unitInterval.symm t), fun i => ?_⟩
    simpa using (hp.2 (σ⁻¹ i)).reverse

def generated := Subgroup.closure ({sigma,tau} : Set Perm)

lemma lower : generated ≤ monodromy := by
  obtain ⟨a,b⟩ := smallLoops (e := 1/2) (by norm_num) (by norm_num)
  apply (Subgroup.closure_le _).mpr
  intro σ h
  rcases h with rfl | h
  · exact ⟨_, a⟩
  · rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ (show tau ∈ monodromy from ⟨_,b⟩)

def sOrder : Perm := Equiv.swap (1:Dot) 2 * Equiv.swap 3 4
def tOrder : Perm := Equiv.swap (0:Dot) 1 * Equiv.swap 2 3

lemma cycles (i : Dot) :
    rank (sigma i) = sOrder (rank i) ∧ rank (tau i) = tOrder (rank i) := by
  fin_cases i <;> decide

lemma pentagon : sigma * tau = rot 1 := by
  apply Equiv.ext
  intro i
  change 0 - (-1 - i) = 1 + i
  abel

open scoped Fin.CommRing

lemma powers (n : ℕ) (i : Dot) : (rot 1 ^ n) i = (n:Dot) + i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ]
    change (1:Dot) + ((n:Dot) + i) = _
    abel

lemma symmetries : range action ⊆ (generated : Set Perm) := by
  have s : sigma ∈ generated := Subgroup.subset_closure (by simp)
  have t : tau ∈ generated := Subgroup.subset_closure (by simp)
  have r : rot 1 ∈ generated := pentagon ▸ generated.mul_mem s t
  have all (a : Dot) : rot a ∈ generated := by
    have e : rot a = rot 1 ^ a.val := by
      apply Equiv.ext
      intro i
      rw [powers, Fin.cast_val_eq_self]
      rfl
    rw [e]
    exact generated.pow_mem r _
  rintro _ ⟨⟨b,i⟩,rfl⟩
  cases b
  · exact all i
  · have e : mirror i = rot i * sigma := by
      apply Equiv.ext
      intro j
      change i - j = i + (0 - j)
      abel
    change mirror i ∈ generated
    rw [e]
    exact generated.mul_mem (all i) s

lemma full : (monodromy : Set Perm) = range action := by
  refine Set.Subset.antisymm ?_ (fun _ h => lower (symmetries h))
  rintro σ ⟨p,h⟩
  exact upper h

lemma generate : monodromy = generated := by
  refine le_antisymm ?_ lower
  intro σ h
  exact symmetries (full ▸ (show σ ∈ (monodromy : Set Perm) from h))


/-- The formula at all parameters, its analytic realizations off the two
critical values, the four critical points, and the full group at zero.
The permutation of each admissible loop can equally be defined by analytic
continuation of inverse germs. The last two set statements give both the
explicit description and the cardinality of this group. -/
theorem solution :
    (∀ t : ℂ, (∃ d v : ℂ, d^2 = t^2-1 ∧ v^5 = t+d) ∧
      ∀ d v : ℂ, d^2 = t^2-1 → v^5 = t+d → t+d ≠ 0 ∧ v ≠ 0 ∧ P ((v+1/v)/2) = t) ∧
    (∀ t d v : ℂ, t^2 ≠ 1 → d^2 = t^2-1 → v^5 = t+d →
      ∃ (r : ℝ) (D V : ℂ → ℂ), 0 < r ∧ D t = d ∧ V t = v ∧
        ∀ z ∈ Metric.ball t r, AnalyticAt ℂ D z ∧ AnalyticAt ℂ V z ∧
          D z ^ 2 = z^2-1 ∧ V z ^ 5 = z+D z ∧ V z ≠ 0 ∧ P ((V z+1/V z)/2) = z) ∧
    {x | deriv P x = 0} = range c ∧ {x | deriv P x = 0}.ncard = 4 ∧
    (∀ i, P (c i) = (-1:ℂ)^(i.val+1)) ∧
    (∀ t, (∃ z, P z = t ∧ deriv P z = 0) ↔ t = 1 ∨ t = -1) ∧
    StrictAnti realRoot ∧ Function.Injective label ∧ {z | P z = 0} = range label ∧
    (∀ i, label i = realRoot (rank i)) ∧
    (∀ e : ℝ, 0 < e → e < 1 → Acts (Angles.plus e) sigma ∧ Acts (Angles.minus e) tau) ∧
    (∀ i, rank (sigma i) = sOrder (rank i) ∧ rank (tau i) = tOrder (rank i)) ∧
    sigma * tau = rot 1 ∧
    (∀ p : Path (0:ℂ) 0, (∀ t, safe (p t)) →
      (∃! σ, Acts p σ) ∧ ∀ σ, (Acts p σ ↔ ∀ (i : Dot) (f g : ℂ → ℂ),
        Branch P 0 (label i) f → Branch P 0 (label (σ i)) g → Continues p f g)) ∧
    monodromy = Subgroup.closure ({sigma,tau} : Set Perm) ∧
    (monodromy : Set Perm) = range action ∧ (monodromy : Set Perm).ncard = 10 := by
  refine ⟨formula, onDisc, criticalRoots, ?_, cVal, critical, order, distinct,
    zeroFibre distinct label_zero, realLabel, fun _ => smallLoops, cycles, pentagon,
    fun p h => ⟨allLoops p h, germs p h⟩, generate, full, full.symm ▸ ten⟩
  rw [criticalRoots, ncard_range_of_injective cInj, Nat.card_eq_fintype_card, Fintype.card_fin]

end
end Arche.Lessons.Astra.FldFormulas4.Symmetries
