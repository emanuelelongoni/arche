import Mathlib

open Real Set Filter MeasureTheory
open scoped ENNReal Topology Interval
noncomputable section
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Quotients

def remainder (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (remainder x n)⁻¹ - ⌊(remainder x n)⁻¹⌋₊

/-- Zero-based partial quotients. A zero remainder gives zeros after termination. -/
def digit (x : ℝ) (n : ℕ) : ℕ := ⌊(remainder x n)⁻¹⌋₊

def cylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x ∈ Ioo (0:ℝ) 1 | ∀ i < n, digit x i = a i}

private lemma rem_mem {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    remainder x n ∈ Ico (0:ℝ) 1 := by
  induction n with
  | zero => exact ⟨hx.1.le,hx.2⟩
  | succ n ih =>
    rw [remainder]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (inv_nonneg.mpr ih.1)),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

def mob (p r q s t : ℝ) : ℝ := (p + r*t)/(q+s*t)

private lemma shape (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i < n, 0 < a i) :
    ∃ p r q s : ℝ, 0 < q ∧ 0 ≤ s ∧ s ≤ q ∧ |r*q-p*s| = 1 ∧
      (∀ x ∈ cylinder a n, x = mob p r q s (remainder x n)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, mob p r q s t ∈ cylinder a n ∧ remainder (mob p r q s t) n = t) := by
  induction n with
  | zero =>
    refine ⟨0,1,1,0,?_⟩
    simp [mob,remainder,cylinder]
  | succ n ih =>
    obtain ⟨p,r,q,s,hq,hs,hsq,det,fw,bw⟩ := ih (fun i hi => ha i (by omega))
    let b : ℝ := a n
    have hb : 1 ≤ b := by unfold b; exact_mod_cast (show 1 ≤ a n from ha n (by omega))
    have bp : 0 < b := by linarith
    have qle : q ≤ q*b+s := by nlinarith
    refine ⟨p*b+r,p,q*b+s,q,hq.trans_le qle,hq.le,qle,?_,?_,?_⟩
    · rw [show p*(q*b+s)-(p*b+r)*q = -(r*q-p*s) by ring,abs_neg,det]
    · intro x hx
      have ht := rem_mem hx.1 n
      have e : digit x n = a n := hx.2 _ (by omega)
      have nz : remainder x n ≠ 0 := by
        intro h
        simp [digit,h] at e
        exact (ha n (by omega)).ne e
      have eq : b + remainder x (n+1) = (remainder x n)⁻¹ := by
        change (a n : ℝ) + ((remainder x n)⁻¹ - (digit x n : ℝ)) = _
        rw [e,add_sub_cancel]
      have bb : 0 < b + remainder x (n+1) := eq.symm ▸ inv_pos.mpr (ht.1.lt_of_ne nz.symm)
      have eq' : remainder x n = (b + remainder x (n+1))⁻¹ := by rw [eq,inv_inv]
      refine (fw x ⟨hx.1,fun i hi => hx.2 i (by omega)⟩).trans ?_
      rw [eq']
      have := (rem_mem hx.1 (n+1)).1
      unfold mob
      field_simp
      ring
    · intro t ht
      have bt : 1 < b+t := by linarith [ht.1]
      have pos : 0 < b+t := by linarith
      obtain ⟨cx,rx⟩ := bw (b+t)⁻¹ ⟨inv_pos.mpr pos,(inv_lt_one₀ pos).mpr bt⟩
      have tp := ht.1
      have eq : mob p r q s (b+t)⁻¹ = mob (p*b+r) p (q*b+s) q t := by
        unfold mob
        field_simp
        ring
      rw [← eq]
      have d : digit (mob p r q s (b+t)⁻¹) n = a n := by
        rw [digit,rx,inv_inv,Nat.floor_eq_iff pos.le]
        change b ≤ b+t ∧ b+t < b+1
        constructor <;> linarith [ht.2]
      refine ⟨⟨cx.1,fun i hi => ?_⟩,?_⟩
      · rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
        · exact d
        exact cx.2 _ h
      · unfold digit at d
        rw [remainder,d,rx,inv_inv]
        change b+t-b = t
        ring

private lemma length {p r q s L : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    (det : |r*q-p*s| = 1) (hl : 0 < L) {A : Set ℝ}
    (fw : ∀ x ∈ A, ∃ t ∈ Icc 0 L, mob p r q s t = x)
    (bw : ∀ t ∈ Ioo 0 L, mob p r q s t ∈ A) :
    volume.real A = L/(q*(q+s*L)) := by
  let f := mob p r q s
  have pos (t) (ht : t ∈ Icc 0 L) : 0 < q+s*t := by have := ht.1; positivity
  have cont : ContinuousOn f [[0,L]] := by
    rw [uIcc_of_le hl.le]
    exact (continuous_const.add (continuous_const.mul continuous_id')).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id')).continuousOn
      (fun t ht => (pos t ht).ne')
  have im : f '' Icc 0 L = [[f 0,f L]] := by
    rw [← uIcc_of_le hl.le]
    rcases le_total 0 (r*q-p*s) with h|h
    · apply cont.image_uIcc_of_monotoneOn
      rw [uIcc_of_le hl.le]
      intro a ha b hb ab
      change (p+r*a)/(q+s*a) ≤ (p+r*b)/(q+s*b)
      rw [div_le_div_iff₀ (pos a ha) (pos b hb)]
      linarith only [mul_nonneg h (sub_nonneg.mpr ab)]
    · apply cont.image_uIcc_of_antitoneOn
      rw [uIcc_of_le hl.le]
      intro a ha b hb ab
      change (p+r*b)/(q+s*b) ≤ (p+r*a)/(q+s*a)
      rw [div_le_div_iff₀ (pos b hb) (pos a ha)]
      linarith only [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ab)]
  have sup : A ⊆ [[f 0,f L]] := by rw [← im]; exact fun x hx => fw x hx
  have low : uIoo (f 0) (f L) ⊆ A := by
    intro x hx
    obtain ⟨t,ht,e⟩ := (show x ∈ f '' Icc 0 L by rw [im]; exact uIoo_subset_uIcc_self hx)
    subst x
    refine bw t ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl
      simp at hx
    · rintro rfl
      simp at hx
  have eq : volume A = ENNReal.ofReal |f L - f 0| :=
    le_antisymm ((measure_mono sup).trans_eq volume_interval)
      (volume_uIoo.symm.trans_le (measure_mono low))
  have diff : f L - f 0 = (r*q-p*s)*L/(q*(q+s*L)) := by
    simp only [f,mob,mul_zero,add_zero]
    field_simp
    ring
  rw [measureReal_def,eq,ENNReal.toReal_ofReal (abs_nonneg _),diff,abs_div,abs_mul,
    det,one_mul,abs_of_pos hl,abs_of_pos (by positivity : 0 < q*(q+s*L))]

theorem next_quotient (a : ℕ → ℕ) (n k : ℕ) (ha : ∀ i < n, 0 < a i) (hk : 1 ≤ k) :
    0 < volume.real (cylinder a n) ∧
    volume.real {x ∈ cylinder a n | k ≤ digit x n} / volume.real (cylinder a n)
      ∈ Icc (1/(k:ℝ)) (2/(k:ℝ)) := by
  obtain ⟨p,r,q,s,hq,hs,hsq,det,fw,bw⟩ := shape a n ha
  have len := length hq hs det zero_lt_one (A := cylinder a n)
    (fun x hx => ⟨_,Ico_subset_Icc_self (rem_mem hx.1 n),(fw x hx).symm⟩)
    (fun t ht => (bw t ht).1)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pk : (0:ℝ) < k := by linarith
  have tail := length hq hs det (inv_pos.mpr pk) (A := {x ∈ cylinder a n | k ≤ digit x n})
    (by
      rintro x ⟨hx,dx⟩
      have hp := (rem_mem hx.1 n).1
      have le := (Nat.le_floor_iff (inv_nonneg.mpr hp)).mp dx
      exact ⟨_,⟨hp,by simpa using (inv_anti₀ pk le)⟩,(fw x hx).symm⟩)
    (by
      intro t ht
      obtain ⟨hx,eq⟩ := bw t ⟨ht.1, ht.2.trans_le (inv_le_one_of_one_le₀ kp)⟩
      refine ⟨hx,?_⟩
      rw [digit,eq,Nat.le_floor_iff (inv_nonneg.mpr ht.1.le)]
      simpa using inv_anti₀ ht.1 ht.2.le)
  rw [tail,len,mul_one]
  have ratio : (k:ℝ)⁻¹/(q*(q+s*(k:ℝ)⁻¹))/(1/(q*(q+s))) = (q+s)/(k*q+s) := by
    field_simp
  rw [ratio]
  refine ⟨by positivity,?_ ,?_⟩
  · rw [div_le_div_iff₀ pk (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) pk]
    nlinarith

private lemma meas (n : ℕ) : Measurable (fun x : ℝ => digit x n) := by
  have h (i : ℕ) : Measurable (fun x : ℝ => remainder x i) := by
    induction i with
    | zero => exact measurable_id
    | succ i ih => exact ih.inv.sub ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ih.inv.nat_floor)
  exact (h n).inv.nat_floor

private lemma meas_cyl (a : ℕ → ℕ) (n : ℕ) : MeasurableSet (cylinder a n) :=
  by
    unfold cylinder
    change MeasurableSet (Ioo (0:ℝ) 1 ∩ {x | ∀ i < n, digit x i = a i})
    apply measurableSet_Ioo.inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (meas i) (measurableSet_singleton (a i))

private lemma fin {s : Set ℝ} (h : s ⊆ Ioo 0 1) : volume s ≠ ∞ :=
  measure_ne_top_of_subset h (by simp [volume_Ioo])

private def small (c n : ℕ) : Set ℝ :=
  {x ∈ Ioo (0:ℝ) 1 | ∀ i < n, 0 < digit x i ∧ digit x i < c*(i+1)}

private abbrev Words (c n : ℕ) := (i : Fin n) → ↥(Finset.Ico 1 (c*(i.val+1)))
private def seq {c n : ℕ} (w : Words c n) (i : ℕ) : ℕ :=
  if h : i < n then (w ⟨i,h⟩).val else 1

private lemma drop (c n : ℕ) (hc : 0 < c) :
    volume.real (small c (n+1)) ≤
    (1 - 1 / ((c:ℝ)*(n+1))) * volume.real (small c n) := by
  let C := fun w : Words c n => cylinder (seq w) n
  have cover : small c n = ⋃ w, C w := by
    ext x
    constructor
    · intro h
      let w : Words c n := fun i => ⟨digit x i,Finset.mem_Ico.mpr (h.2 i i.isLt)⟩
      exact mem_iUnion.mpr ⟨w,h.1,fun i hi => by simp [seq,hi,w]⟩
    intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    refine ⟨hw.1,fun i hi => ?_⟩
    rw [hw.2 i hi,seq,dite_eq_left hi]
    exact Finset.mem_Ico.mp (w ⟨i,hi⟩).property
  have dis : Pairwise (fun w u => Disjoint (C w) (C u)) := by
    intro w u h
    apply disjoint_left.mpr
    intro x hx hy
    apply h
    funext i
    apply Subtype.ext
    simpa [seq,i.isLt] using (hx.2 i i.isLt).symm.trans (hy.2 i i.isLt)
  let k := c*(n+1)
  let D := fun w => {x ∈ C w | k ≤ digit x n}
  have sub : small c (n+1) ⊆ ⋃ w, C w \ D w := by
    intro x hx
    have h : x ∈ small c n := ⟨hx.1,fun i hi => hx.2 i (by omega)⟩
    rw [cover] at h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨w,hw,fun he => (hx.2 n (by omega)).2.not_ge he.2⟩
  have cf (w) : volume (C w) ≠ ∞ := fin (fun _ hx => hx.1)
  have cm (w) : MeasurableSet (C w) := meas_cyl _ _
  refine (measureReal_mono sub (fin (by
    intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    exact hw.1.1))).trans ?_
  rw [cover,measureReal_iUnion_fintype dis cm cf, Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hd : MeasurableSet (D w) := (cm w).inter ((meas n) measurableSet_Ici)
  rw [measureReal_sdiff (show D w ⊆ C w from fun _ h => h.1) hd (cf w)]
  have pos (i) (hi : i < n) : 0 < seq w i := by
    rw [seq,dite_eq_left hi]
    exact (Finset.mem_Ico.mp (w ⟨i,hi⟩).property).1
  have h := next_quotient (seq w) n k pos (Nat.mul_pos hc (Nat.succ_pos _))
  have le : 1/(k:ℝ)*volume.real (C w) ≤ volume.real (D w) := (le_div_iff₀ h.1).mp h.2.1
  unfold k at le
  push_cast at le
  linarith

/-- If the surviving set had positive length, its losses would dominate
a positive multiple of the harmonic series. -/
private lemma null (c : ℕ) (hc : 0 < c) : volume (⋂ n, small c n) = 0 := by
  let A := ⋂ n, small c n
  let u := fun n => volume.real (small c n)
  have f (n) : volume (small c n) ≠ ∞ := fin (fun _ h => h.1)
  have lower (n) : volume.real A ≤ u n :=
    measureReal_mono (iInter_subset (small c) n) (f n)
  apply (measureReal_eq_zero_iff (measure_ne_top_of_subset (iInter_subset (small c) 0) (f 0))).mp
  change volume.real A = 0
  by_contra nz
  have pos := lt_of_le_of_ne (measureReal_nonneg (μ := volume) (s := A)) (Ne.symm nz)
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  let d := volume.real A / c
  have dp : 0 < d := div_pos pos cp
  have step (n : ℕ) : d*(1/(n+1:ℝ)) ≤ u n - u (n+1) := by
    have h : u (n+1) ≤ (1-1/((c:ℝ)*(n+1))) * u n := drop c n hc
    calc
      _ = 1/((c:ℝ)*(n+1)) * volume.real A := by unfold d; field_simp
      _ ≤ 1/((c:ℝ)*(n+1)) * u n := by gcongr; exact lower n
      _ ≤ _ := by linarith
  obtain ⟨N,hN⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (u 0 / d))).exists
  have h := Finset.sum_le_sum (s := Finset.range N) (fun i _ => step i)
  rw [← Finset.mul_sum,Finset.sum_range_sub'] at h
  nlinarith [(div_lt_iff₀ dp).mp hN,lower N]

private lemma positive {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (irr : Irrational x) (n : ℕ) :
    0 < digit x n := by
  have h (i : ℕ) : Irrational (remainder x i) := by
    induction i with
    | zero => exact irr
    | succ i ih => exact ih.inv.sub_natCast _
  have hp := (rem_mem hx n).1.lt_of_ne (h n).ne_zero.symm
  exact Nat.floor_pos.mpr ((one_lt_inv₀ hp).mpr (rem_mem hx n).2).le

def average (x : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, (digit x i : ℝ)) / n

theorem quotients_no_bound :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), ∀ B : ℝ, ∃ n : ℕ, 0 < n ∧ B < average x n := by
  have ir : ∀ᵐ x : ℝ ∂volume, Irrational x := by
    have h := (Set.countable_range (fun q : ℚ => (q:ℝ))).measure_zero (μ := volume)
    exact compl_mem_ae_iff.mpr h
  have escape : ∀ᵐ x : ℝ ∂volume, ∀ c : ℕ, x ∉ ⋂ n, small (c+1) n :=
    ae_all_iff.mpr fun c => compl_mem_ae_iff.mpr (null _ (by omega))
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ir,escape] with x irr ex hx B
  obtain ⟨c,hc⟩ := exists_nat_gt B
  have big : ∃ i, (c+1)*(i+1) ≤ digit x i := by
    by_contra! h
    exact ex c (mem_iInter.mpr fun n => ⟨hx,fun i _ => ⟨positive hx irr i,h i⟩⟩)
  obtain ⟨i,hi⟩ := big
  refine ⟨i+1,by omega,?_⟩
  apply lt_of_lt_of_le (show B < ((c+1:ℕ):ℝ) by push_cast; linarith)
  rw [average,le_div_iff₀ (by positivity)]
  exact (show ((c+1:ℕ):ℝ)*((i+1:ℕ):ℝ) ≤ digit x i by exact_mod_cast hi).trans
    (Finset.single_le_sum (f := fun j => (digit x j:ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega)))

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Quotients
