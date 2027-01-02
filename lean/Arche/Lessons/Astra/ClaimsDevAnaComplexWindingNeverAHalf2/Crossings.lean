import Mathlib

open Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Crossings

/-- Angles measured in full turns. Positive reals have integral angle,
negative reals have half-integral angle. Count times modulo the endpoints. -/
def positive (θ : ℝ → ℝ) (t : ℝ) := ∃ n : ℤ, θ t = n
def negative (θ : ℝ → ℝ) (t : ℝ) := ∃ n : ℤ, θ t = n + 1/2

def rises (θ : ℝ → ℝ) (t : ℝ) :=
  ∀ᶠ s in 𝓝 t, (s < t → θ s < θ t) ∧ (t < s → θ t < θ s)

def falls (θ : ℝ → ℝ) (t : ℝ) :=
  ∀ᶠ s in 𝓝 t, (s < t → θ t < θ s) ∧ (t < s → θ s < θ t)

/-- Start away from the finite set of crossings, as in the reading. -/
structure Data (θ : ℝ → ℝ) (U D : Finset ℝ) : Prop where
  ct : ContinuousOn θ (Icc 0 1)
  loop : ∃ n : ℤ, θ 1 - θ 0 = n
  start : ¬ positive θ 0
  hits : ∀ t, (t ∈ U ∨ t ∈ D) ↔ t ∈ Icc (0:ℝ) 1 ∧ positive θ t
  dis : Disjoint U D
  up : ∀ t ∈ U, rises θ t
  down : ∀ t ∈ D, falls θ t
  cu : U.card = 5
  cd : D.card = 2

private def jump (up : Bool) (r t : ℝ) : ℤ :=
  if up then (if r ≤ t then 1 else 0) else (if r < t then 1 else 0)

private def tally (up : Bool) (A : Finset ℝ) (t : ℝ) : ℤ := ∑ r ∈ A, jump up r t

private lemma delta (up : Bool) (A : Finset ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, tally up A s - tally up A t =
      if t ∈ A then jump up t s - jump up t t else 0 := by
  have away : ∀ᶠ s in 𝓝 t, ∀ r ∈ A.erase t, jump up r s = jump up r t := by
    rw [eventually_all_finset]
    intro r hr
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hr).1 with h|h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [jump,h,h.le,hs,le_of_lt hs]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [jump,h.not_ge,h.not_gt,not_le_of_gt hs,not_lt_of_ge (le_of_lt hs)]
  filter_upwards [away] with s hs
  unfold tally
  rw [← Finset.sum_sub_distrib]
  split_ifs with ht
  · rw [Finset.sum_eq_single_of_mem t ht]
    intro r hr hn
    exact sub_eq_zero.mpr (hs r (Finset.mem_erase.mpr ⟨hn,hr⟩))
  · rw [Finset.erase_eq_of_notMem ht] at hs
    exact Finset.sum_eq_zero fun r hr => sub_eq_zero.mpr (hs r hr)

private lemma corrected {θ : ℝ → ℝ} {U D : Finset ℝ} (H : Data θ U D) :
    ContinuousOn (fun t => ⌊θ t⌋ - tally true U t + tally false D t) (Icc 0 1) := by
  intro t ht
  have hct := (H.ct t ht).tendsto
  have ht' : (t ∈ U ∨ t ∈ D) ↔ positive θ t := by rw [H.hits, and_iff_right ht]
  apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
  by_cases hit : t ∈ U ∨ t ∈ D
  · obtain ⟨n,hn⟩ := ht'.mp hit
    have ht0 : ⌊θ t⌋ = n := by rw [hn,Int.floor_intCast]
    have lo : (n:ℝ) - 1 < θ t := by linarith
    have hi : θ t < (n:ℝ) + 1 := by linarith
    have uc : ∀ᶠ s in 𝓝 t, t ∈ U → (s < t → θ s < θ t) ∧ (t < s → θ t < θ s) := by
      by_cases h : t ∈ U
      · simpa [h,rises] using H.up t h
      · simp [h]
    have dc : ∀ᶠ s in 𝓝 t, t ∈ D → (s < t → θ t < θ s) ∧ (t < s → θ s < θ t) := by
      by_cases h : t ∈ D
      · simpa [h,falls] using H.down t h
      · simp [h]
    filter_upwards [uc.filter_mono nhdsWithin_le_nhds, dc.filter_mono nhdsWithin_le_nhds,
      hct.eventually_const_lt lo, hct.eventually_lt_const hi,
      (delta true U t).filter_mono nhdsWithin_le_nhds,
      (delta false D t).filter_mono nhdsWithin_le_nhds] with s su sd hl hr hu hd
    have low (h : θ s < θ t) : ⌊θ s⌋ = n-1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have high (h : θ t < θ s) : ⌊θ s⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith,hr⟩
    rcases hit with u|d
    · have d := Finset.disjoint_left.mp H.dis u
      simp only [ite_eq_left u, ite_eq_right d,jump,ite_true,le_refl] at hu hd
      rcases lt_trichotomy s t with h|rfl|h
      · rw [ite_eq_right h.not_ge] at hu
        rw [low ((su u).1 h)]
        omega
      · rfl
      · rw [ite_eq_left h.le] at hu
        rw [high ((su u).2 h)]
        omega
    · have u := Finset.disjoint_right.mp H.dis d
      simp [u,d,jump] at hu hd
      rcases lt_trichotomy s t with h|rfl|h
      · rw [ite_eq_right h.not_gt] at hd
        rw [high ((sd d).1 h)]
        omega
      · rfl
      · rw [ite_eq_left h] at hd
        rw [low ((sd d).2 h)]
        omega
  · have miss := hit
    push Not at hit
    have hlt : (⌊θ t⌋:ℝ) < θ t := lt_of_le_of_ne (Int.floor_le _) fun e =>
      miss (ht'.mpr ⟨_,e.symm⟩)
    filter_upwards [hct.eventually_const_lt hlt, hct.eventually_lt_const (Int.lt_floor_add_one _),
      (delta true U t).filter_mono nhdsWithin_le_nhds,
      (delta false D t).filter_mono nhdsWithin_le_nhds] with s hl hr hu hd
    have e := Int.floor_eq_iff.mpr ⟨hl.le,hr⟩
    simp only [ite_eq_right hit.1,ite_eq_right hit.2] at hu hd
    omega

private lemma counts (A : Finset ℝ) (h : ∀ t ∈ A, t ∈ Ioo (0:ℝ) 1) (b : Bool) :
    tally b A 0 = 0 ∧ tally b A 1 = A.card := by
  constructor
  · refine Finset.sum_eq_zero fun t ht => ?_
    have h0 := (h t ht).1
    simp [jump,h0.not_ge,h0.not_gt]
  · unfold tally
    rw [Finset.sum_congr (s₂ := A) (g := fun _ => (1:ℤ)) rfl]
    · simp
    · intro t ht
      have h1 := (h t ht).2
      simp [jump,h1,h1.le]

private lemma winding {θ : ℝ → ℝ} {U D : Finset ℝ} (H : Data θ U D) : θ 1 - θ 0 = 3 := by
  obtain ⟨n,hn⟩ := H.loop
  have inner (t : ℝ) (h : t ∈ U ∨ t ∈ D) : t ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨⟨h0,h1⟩,hr⟩ := (H.hits t).mp h
    refine ⟨h0.lt_of_ne fun e => H.start (by rwa [e]),h1.lt_of_ne ?_⟩
    rintro rfl
    obtain ⟨k,hk⟩ := hr
    exact H.start ⟨k-n, by push_cast; linarith⟩
  have cU := counts U (fun t h => inner t (.inl h)) true
  have cD := counts D (fun t h => inner t (.inr h)) false
  have eq := isPreconnected_Icc.constant (corrected H) (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one)
  simp only [cU.1,cU.2,cD.1,cD.2,sub_zero,add_zero,H.cu,H.cd,
    show θ 1 = θ 0 + n by linarith,Int.floor_add_intCast] at eq
  rw [hn, show n = 3 by omega]
  norm_num

private lemma lower {θ : ℝ → ℝ} {U D : Finset ℝ} (H : Data θ U D) :
    ∃ t : Fin 3 → ℝ, Function.Injective t ∧ ∀ i, t i ∈ Ico (0:ℝ) 1 ∧ negative θ (t i) := by
  let k := ⌈θ 0 - 1/2⌉
  have hv (i : Fin 3) : ∃ s ∈ Ico (0:ℝ) 1, θ s = ↑(k+(i.val:ℤ)) + 1/2 := by
    have lo := Int.le_ceil (θ 0 - 1/2)
    have hi := Int.ceil_lt_add_one (θ 0 - 1/2)
    have il : (0:ℝ) ≤ i.val := by positivity
    have ih : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    have g : ↑(k+(i.val:ℤ)) + 1/2 < θ 1 := by
      unfold k; push_cast; linarith [winding H]
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc zero_le_one H.ct
      (show ↑(k+(i.val:ℤ)) + 1/2 ∈ Icc (θ 0) (θ 1) from
        ⟨by unfold k; push_cast; linarith,g.le⟩)
    exact ⟨s,⟨hs.1,hs.2.lt_of_ne (by rintro rfl; exact g.ne e.symm)⟩,e⟩
  choose t ht he using hv
  refine ⟨t,?_,fun i => ⟨ht i,_,he i⟩⟩
  intro i j hij
  have e := (he i).symm.trans ((congrArg θ hij).trans (he j))
  push_cast at e
  exact Fin.ext (by exact_mod_cast (show (i.val:ℝ) = j.val by linarith))

-- Two excursions over angle zero and back, followed by three uninterrupted turns.
private def zig (t : ℝ) :=
  if t ≤ 1/8 then 4*t-1/4 else
  if t ≤ 2/8 then 3/4-4*t else
  if t ≤ 3/8 then 4*t-5/4 else
  if t ≤ 4/8 then 7/4-4*t else 6*t-13/4

private def A : Finset ℝ := {1/16,5/16,13/24,17/24,21/24}
private def B : Finset ℝ := {3/16,7/16}
private def C : Finset ℝ := {15/24,19/24,23/24}

private lemma bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    -1/4 ≤ zig t ∧ zig t ≤ 11/4 := by
  obtain ⟨hl,hr⟩ := ht
  unfold zig
  split_ifs <;> constructor <;> linarith

private lemma hit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : positive zig t) :
    t ∈ A ∨ t ∈ B := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨hl,hr⟩ := bounds ht
  have l : -1 < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
  have r : n < 3 := by exact_mod_cast (show (n:ℝ) < 3 by linarith)
  have l' : 0 ≤ n := by omega
  simp only [A,B,Finset.mem_insert,Finset.mem_singleton]
  unfold zig at hn
  interval_cases n <;> norm_num at hn <;> split_ifs at hn <;> grind

private lemma opposite : ∀ t, t ∈ C ↔ t ∈ Ico (0:ℝ) 1 ∧ negative zig t := by
  intro t
  simp only [C,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨by norm_num,0,by norm_num [zig]⟩
    · exact ⟨by norm_num,1,by norm_num [zig]⟩
    · exact ⟨by norm_num,2,by norm_num [zig]⟩
  · rintro ⟨ht,n,hn⟩
    obtain ⟨hl,hr⟩ := bounds (Ico_subset_Icc_self ht)
    have l : -1 < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have r : n < 3 := by exact_mod_cast (show (n:ℝ) < 3 by linarith)
    have l' : 0 ≤ n := by omega
    unfold zig at hn
    obtain ⟨ha,hb⟩ := ht
    have hc : n ≤ 2 := by omega
    clear l r hl hr
    interval_cases n <;> norm_num at hn <;> split_ifs at hn <;>
      first | (left; linarith) | (right;left;linarith) | (right;right;linarith)

set_option maxHeartbeats 1000000 in
private lemma zigData : Data zig A B := by
  constructor
  · apply Continuous.continuousOn
    unfold zig
    repeat' first | apply Continuous.if_le | fun_prop | (intro x e; rw [e]; norm_num)
  · exact ⟨3,by norm_num [zig]⟩
  · rintro ⟨n,hn⟩
    norm_num [zig] at hn
    have l : -1 < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have r : n < 0 := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
    omega
  · intro t
    refine ⟨?_,fun h => hit h.1 h.2⟩
    simp only [A,B,Finset.mem_insert,Finset.mem_singleton]
    rintro ((rfl|rfl|rfl|rfl|rfl)|rfl|rfl)
    · exact ⟨by norm_num,0,by norm_num [zig]⟩
    · exact ⟨by norm_num,0,by norm_num [zig]⟩
    · exact ⟨by norm_num,0,by norm_num [zig]⟩
    · exact ⟨by norm_num,1,by norm_num [zig]⟩
    · exact ⟨by norm_num,2,by norm_num [zig]⟩
    · exact ⟨by norm_num,0,by norm_num [zig]⟩
    · exact ⟨by norm_num,0,by norm_num [zig]⟩
  · norm_num [A,B,Finset.disjoint_left]
  · intro t ht
    unfold rises
    filter_upwards [lt_mem_nhds (show t-1/100 < t by linarith),
      gt_mem_nhds (show t < t+1/100 by linarith)] with s hs hr
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num [zig] <;> split_ifs <;> grind
  · intro t ht
    unfold falls
    filter_upwards [lt_mem_nhds (show t-1/100 < t by linarith),
      gt_mem_nhds (show t < t+1/100 by linarith)] with s hs hr
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> norm_num [zig] <;> split_ifs <;> grind
  · norm_num [A,Finset.card_insert_of_notMem]
  · norm_num [B,Finset.card_insert_of_notMem]

theorem certificate :
    (∀ (θ : ℝ → ℝ) (U D : Finset ℝ), Data θ U D →
      θ 1 - θ 0 = 3 ∧
      ∃ t : Fin 3 → ℝ, Function.Injective t ∧ ∀ i, t i ∈ Ico (0:ℝ) 1 ∧ negative θ (t i)) ∧
    ∃ (θ : ℝ → ℝ) (U D M : Finset ℝ), Data θ U D ∧ M.card = 3 ∧
      ∀ t, t ∈ M ↔ t ∈ Ico (0:ℝ) 1 ∧ negative θ t :=
  ⟨fun _ _ _ h => ⟨winding h, lower h⟩,
    zig,A,B,C,zigData,by norm_num [C,Finset.card_insert_of_notMem],opposite⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Crossings
