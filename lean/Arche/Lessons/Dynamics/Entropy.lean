import Mathlib
namespace Arche.Lessons.Dynamics.Entropy
open Set Filter Function Topology
noncomputable section
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
def counts (T : X → X) (ε : ℝ) (n : ℕ) := {k : ℕ | ∃ a : Fin k → X,
  ∀ i j, i ≠ j → ∃ t < n, ε ≤ dist (T^[t] (a i)) (T^[t] (a j))}
def sep (T : X → X) (ε : ℝ) (n : ℕ) := sSup (counts T ε n)
def rate (w : ℕ → ℕ) (n : ℕ) := Real.log (w n) / n
def growth (T : X → X) (ε : ℝ) := limsup (fun n => ENNReal.ofReal (rate (sep T ε) n)) atTop
def entropy (T : X → X) := ⨆ ε : Set.Ioi (0:ℝ), growth T ε

section Compact
variable [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
  {T : X → X} {S : Y → Y}

omit [Nonempty X] in
/-- top.dynamics.entropy.proof, finite packing bound from a finite cover of orbit segments. -/
theorem bound (T : X → X) {ε : ℝ} (p : 0 < ε) (n : ℕ) :
    BddAbove (counts T ε n) := by
  obtain ⟨s,_,hs,cov⟩ := (isCompact_univ (X := Fin n → X)).finite_cover_balls (half_pos p)
  have := hs.to_subtype
  refine ⟨Nat.card s,?_⟩
  rintro k ⟨a,h⟩
  let v : Fin k → Fin n → X := fun i j => T^[j.val] (a i)
  have near (i : Fin k) : ∃ y : s, dist (v i) y.val < ε/2 := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (cov (mem_univ (v i)))
    obtain ⟨m,e⟩ := mem_iUnion.mp hy
    exact ⟨⟨y,m⟩,e⟩
  choose g hg using near
  suffices Injective g by simpa using Nat.card_le_card_of_injective g this
  intro i j e
  by_contra ne
  obtain ⟨t,ht,u⟩ := h i j ne
  have r := hg i
  rw [e] at r
  have d := dist_le_pi_dist (v i) (v j) ⟨t,ht⟩
  exact (u.trans d).not_gt ((dist_triangle_right _ _ (g j).val).trans_lt
    (by linarith [hg j]))

omit [CompactSpace X] in
lemma one (T : X → X) (ε : ℝ) (n : ℕ) : 1 ∈ counts T ε n :=
  ⟨fun _ => Classical.arbitrary X, fun i j h => (h (Subsingleton.elim i j)).elim⟩

omit [Nonempty X] in
lemma compare {ε δ : ℝ} (p : 0 < ε) (q : 0 < δ)
    (h : ∀ n, counts S ε n ⊆ counts T δ n) : growth S ε ≤ growth T δ := by
  refine limsup_le_limsup ?_
  filter_upwards with n
  have a : 1 ≤ sep S ε n := le_csSup (bound S p n) (one S ε n)
  have b : sep S ε n ≤ sep T δ n :=
    le_csSup (bound T q n) (h n (Nat.sSup_mem ⟨1,one S ε n⟩ (bound S p n)))
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast a : (0:ℝ) < sep S ε n) (by exact_mod_cast b))
    (by positivity))

lemma anti (T : X → X) : Antitone (fun ε : Ioi (0:ℝ) => growth T ε) := by
  intro a b h
  apply compare b.property a.property
  rintro n k ⟨v,hv⟩
  refine ⟨v,fun i j ne => ?_⟩
  obtain ⟨t,l,r⟩ := hv i j ne
  exact ⟨t,l,le_trans h r⟩

/-- top.dynamics.entropy.proof, outer limit through positive radii decreasing to zero. -/
theorem outer (T : X → X) :
    Tendsto (fun ε : Ioi (0:ℝ) => growth T ε) atBot (𝓝 (entropy T)) :=
  tendsto_atBot_iSup (anti T)

omit [Nonempty X] in
lemma direction (g : X ≃ₜ Y) (h : Semiconj g T S) :
    entropy S ≤ entropy T := by
  apply iSup_le
  intro ε
  obtain ⟨δ,p,u⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε ε.property
  apply le_iSup_of_le (⟨δ,p⟩ : Ioi (0:ℝ))
  apply compare ε.property p
  rintro n k ⟨v,hv⟩
  refine ⟨fun i => g.symm (v i),fun i j ne => ?_⟩
  obtain ⟨t,l,r⟩ := hv i j ne
  refine ⟨t,l,le_of_not_gt fun d => r.not_gt ?_⟩
  simpa only [h.iterate_right t (g.symm (v i)),h.iterate_right t (g.symm (v j)),g.apply_symm_apply] using u d

/-- top.dynamics.entropy.proof, step 2. -/
theorem invariant (g : X ≃ₜ Y) (h : Semiconj g T S) :
    entropy T = entropy S := by
  refine le_antisymm (direction g.symm ?_) (direction g h)
  intro y
  apply g.injective
  simp only [g.apply_symm_apply,h (g.symm y)]
end Compact

attribute [local instance] PiNat.metricSpace
variable {k : ℕ} {A : Set (ℕ → Fin k)}
def shift (x : ℕ → Fin k) := fun i => x (i+1)
def σ (s : MapsTo shift A A) (x : A) : A := ⟨shift x.val,s x.property⟩
def pref (A : Set (ℕ → Fin k)) (n : ℕ) (x : A) : Fin n → Fin k := fun i => x.val i.val
def W (A : Set (ℕ → Fin k)) (n : ℕ) := range (pref A n)
def words (A : Set (ℕ → Fin k)) (n : ℕ) := Nat.card (W A n)
lemma position (s : MapsTo shift A A) (x : A) (i j : ℕ) :
    ((σ s)^[i] x).val j = x.val (j+i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    change ((σ s)^[i] x).val (j+1) = _
    rw [ih,show j+1+i = j+(i+1) by omega]

lemma separate (s : MapsTo shift A A) (m n : ℕ) (hn : 0 < n) (x y : A) :
    (∃ i < n, (1/2:ℝ)^m ≤ dist ((σ s)^[i] x) ((σ s)^[i] y)) ↔
      pref A (n+m) x ≠ pref A (n+m) y := by
  constructor
  · rintro ⟨i,l,h⟩ eq
    have e : ((σ s)^[i] x).val ∈ PiNat.cylinder ((σ s)^[i] y).val (m+1) := by
      intro j hj
      rw [position,position]
      exact congrFun eq ⟨j+i,by omega⟩
    have p := PiNat.mem_cylinder_iff_dist_le.mp e
    exact h.not_gt (p.trans_lt (by rw [pow_succ]; nlinarith [show (0:ℝ) < (1/2)^m by positivity]))
  · intro h
    obtain ⟨j,e⟩ := Function.ne_iff.mp h
    let i := min j.val (n-1)
    have a : i < n := by unfold i; omega
    have b : j.val-i ≤ m := by unfold i; omega
    refine ⟨i,a,le_of_not_gt fun d => e ?_⟩
    have eq := PiNat.apply_eq_of_dist_lt (x := ((σ s)^[i] x).val)
      (y := ((σ s)^[i] y).val) d b
    rw [position,position,Nat.sub_add_cancel (min_le_left _ _)] at eq
    exact eq

def wordOf (A : Set (ℕ → Fin k)) (n : ℕ) : A → W A n := rangeFactorization (pref A n)
lemma sectionW (A : Set (ℕ → Fin k)) (n : ℕ) :
    ∃ r : W A n → A, ∀ w, pref A n (r w) = w.val := by
  choose r h using (fun w : W A n => w.property)
  exact ⟨r,h⟩

lemma pack (s : MapsTo shift A A) (m n : ℕ) (hn : 0 < n) :
    sep (σ s) ((1/2)^m) n = words A (n+m) := by
  have b : words A (n+m) ∈ upperBounds (counts (σ s) ((1/2)^m) n) := by
    rintro l ⟨v,h⟩
    have inj : Injective (wordOf A (n+m) ∘ v) :=
      fun i j e => Classical.byContradiction fun ne => (separate s m n hn _ _).mp (h i j ne) (congrArg Subtype.val e)
    simpa [words] using Nat.card_le_card_of_injective _ inj
  obtain ⟨r,h⟩ := sectionW A (n+m)
  let e := (Finite.equivFin (W A (n+m))).symm
  have t : words A (n+m) ∈ counts (σ s) ((1/2)^m) n := by
    refine ⟨r ∘ e,fun i j ne => (separate s m n hn _ _).mpr ?_⟩
    intro eq
    apply ne
    apply e.injective
    apply Subtype.ext
    exact (h (e i)).symm.trans (eq.trans (h (e j)))
  exact le_antisymm (csSup_le ⟨_,t⟩ b) (le_csSup ⟨_,b⟩ t)

lemma splitWords (s : MapsTo shift A A) (n m : ℕ) :
    words A (n+m) ≤ words A n * words A m := by
  obtain ⟨r,h⟩ := sectionW A (n+m)
  let g := fun w => (wordOf A n (r w),wordOf A m ((σ s)^[n] (r w)))
  have inj : Injective g := by
    intro u v e
    apply Subtype.ext
    rw [← h u,← h v]
    funext j
    by_cases b : j.val < n
    · exact congrFun (congrArg (fun z : W A n × W A m => z.1.val) e) ⟨j,b⟩
    have q := congrFun (congrArg (fun z : W A n × W A m => z.2.val) e)
      ⟨j.val-n,by omega⟩
    change ((σ s)^[n] (r u)).val (j.val-n) = ((σ s)^[n] (r v)).val (j.val-n) at q
    rw [position,position,Nat.sub_add_cancel (by omega : n ≤ j.val)] at q
    exact q
  simpa only [Nat.card_prod,words] using Nat.card_le_card_of_injective g inj

/-- top.dynamics.entropy.proof, step 3. -/
theorem subshift (cl : IsClosed A) (ne : A.Nonempty) (s : MapsTo shift A A) :
    ∃ r : ℝ, Tendsto (rate (words A)) atTop (𝓝 r) ∧ entropy (σ s) = ENNReal.ofReal r := by
  have : Nonempty A := ne.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp cl.isCompact
  have pos (n : ℕ) : 0 < (words A n : ℝ) := by
    have : Nonempty (W A n) := ⟨wordOf A n (Classical.arbitrary A)⟩
    exact_mod_cast (Nat.card_pos (α := W A n))
  have sub : Subadditive (fun n => Real.log (words A n)) := by
    intro n m
    rw [← Real.log_mul (pos n).ne' (pos m).ne']
    exact Real.log_le_log (pos _) (by exact_mod_cast splitWords s n m)
  have lim : Tendsto (rate (words A)) atTop (𝓝 sub.lim) :=
    sub.tendsto_lim ⟨0,by
      rintro _ ⟨n,rfl⟩
      exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)⟩
  have val (m : ℕ) : growth (σ s) ((1/2)^m) = ENNReal.ofReal sub.lim := by
    have H := (lim.comp (tendsto_add_atTop_nat m)).mul
      ((tendsto_const_div_atTop_nhds_zero_nat (m:ℝ)).const_add 1)
    rw [add_zero,mul_one] at H
    apply Tendsto.limsup_eq
    apply ENNReal.tendsto_ofReal
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [rate,comp_apply,pack s m n hn,Nat.cast_add]
    field_simp
  refine ⟨_,lim,le_antisymm (iSup_le fun ε => ?_) ?_⟩
  · obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds ε.property)).exists
    exact (anti (σ s) (a := ⟨(1/2)^m,by rw [mem_Ioi]; positivity⟩) (b := ε) hm.le).trans_eq (val m)
  · exact le_iSup_of_le (⟨(1/2)^0,by norm_num⟩ : Ioi (0:ℝ)) (val 0).ge

def full (k : ℕ) := σ (show MapsTo (@shift k) univ univ from mapsTo_univ _ _)

/-- top.dynamics.entropy.proof, the full shift. -/
theorem fullEntropy (k : ℕ) [NeZero k] : entropy (full k) = ENNReal.ofReal (Real.log k) := by
  obtain ⟨r,h,e⟩ := subshift isClosed_univ univ_nonempty
    (show MapsTo (@shift k) univ univ from mapsTo_univ _ _)
  have card (n : ℕ) : words (univ : Set (ℕ → Fin k)) n = k^n := by
    have w : W (univ : Set (ℕ → Fin k)) n = univ := by
      apply eq_univ_of_forall
      intro v
      exact ⟨⟨fun i => if h : i < n then v ⟨i,h⟩ else 0,mem_univ _⟩,by
        funext i; simp [pref,i.isLt]⟩
    rw [words,w]
    simp [Nat.card_eq_fintype_card]
  have eq : r = Real.log k := by
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rate,card,Nat.cast_pow,Real.log_pow]
    field_simp
  exact e.trans (congrArg ENNReal.ofReal eq)

/-- top.dynamics.entropy.proof, alphabet size is invariant. -/
theorem alphabet {l : ℕ} [NeZero k] [NeZero l]
    (g : (univ : Set (ℕ → Fin k)) ≃ₜ (univ : Set (ℕ → Fin l)))
    (h : Semiconj g (full k) (full l)) : k = l := by
  have C (n : ℕ) : CompactSpace (univ : Set (ℕ → Fin n)) := isCompact_iff_compactSpace.mp isCompact_univ
  have := C k
  have := C l
  have e := invariant g h
  rw [fullEntropy,fullEntropy] at e
  have a := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_ofReal (Real.log_natCast_nonneg _),
    ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at a
  exact_mod_cast Real.log_injOn_pos (show (k:ℝ) ∈ Ioi 0 by rw [mem_Ioi]; exact Nat.cast_pos.mpr (NeZero.pos k))
    (show (l:ℝ) ∈ Ioi 0 by rw [mem_Ioi]; exact Nat.cast_pos.mpr (NeZero.pos l)) a

/-- top.dynamics.entropy.proof, compact systems and sequence spaces. -/
theorem entropyFormula [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (T : X → X) :
    (∀ ε : ℝ, 0 < ε → ∀ n, BddAbove (counts T ε n)) ∧
    Tendsto (fun ε : Ioi (0:ℝ) => growth T ε) atBot (𝓝 (entropy T)) ∧
    (∀ S : Y → Y, ∀ g : X ≃ₜ Y, Semiconj g T S → entropy T = entropy S) ∧
    (∀ k : ℕ, ∀ A : Set (ℕ → Fin k), IsClosed A → A.Nonempty → ∀ s : MapsTo shift A A,
      ∃ r : ℝ, Tendsto (rate (words A)) atTop (𝓝 r) ∧ entropy (σ s) = ENNReal.ofReal r) ∧
    (∀ k : ℕ, [NeZero k] → entropy (full k) = ENNReal.ofReal (Real.log k)) ∧
    ∀ k l : ℕ, [NeZero k] → [NeZero l] →
      ∀ g : (univ : Set (ℕ → Fin k)) ≃ₜ (univ : Set (ℕ → Fin l)),
      Semiconj g (full k) (full l) → k = l :=
  ⟨fun _ h => bound T h,outer T,fun _ => invariant,fun _ _ => subshift,fullEntropy,
   fun _ _ _ _ => alphabet⟩
