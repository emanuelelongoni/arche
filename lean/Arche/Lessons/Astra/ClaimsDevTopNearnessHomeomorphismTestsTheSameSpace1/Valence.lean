import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Valence
open Shared Set Filter
open scoped unitInterval Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {G H : Graph}

-- A direction is an incidence at an endpoint, and a choice of side at an interior point.
def Dir (A : Atlas X G) (x : X) :=
  {d : Dart G // ∃ t, A.arc d.1 t = x ∧ t ≠ tip (!d.2)}

instance (A : Atlas X G) (x : X) : Finite (Dir A x) := by unfold Dir; infer_instance

variable {A : Atlas X G} {x : X}
def base (d : Dir A x) : I := d.property.choose
lemma at_base (d : Dir A x) : A.arc d.val.1 (base d) = x := d.property.choose_spec.1
lemma base_ne (d : Dir A x) : base d ≠ tip (!d.val.2) := d.property.choose_spec.2

lemma base_eq (d : Dir A x) (t : I) (ht : A.arc d.val.1 t = x)
    (hne : t ≠ tip (!d.val.2)) : base d = t := by
  have h := base_ne d
  rcases (A.eq _ _ _ _).mp ((at_base d).trans ht.symm) with h'|⟨b,c,hb,hc,_⟩
  · exact h'.2
  rw [hb] at h
  rw [hc] at hne
  rw [hb,hc]
  cases hd : d.val.2 <;> rw [hd] at h hne <;> cases b <;> cases c <;> simp_all

-- Use only one third of the available interval so opposite ends of a loop remain separate.
def run (b : Bool) (t r : I) : I :=
  ⟨if b then (t:ℝ) - t * r / 3 else (t:ℝ) + (1-t) * r / 3, by
    have ht := t.property.1
    have ht' := t.property.2
    have hr := r.property.1
    have hr' := r.property.2
    split <;> constructor <;> nlinarith⟩

@[simp] lemma run_zero (b : Bool) (t : I) : run b t 0 = t := by
  ext; cases b <;> simp [run]

lemma run_cont (b : Bool) (t : I) : Continuous (run b t) := by
  cases b <;> unfold run <;> simp <;> fun_prop

lemma run_between {b : Bool} {t r : I} (h : t ≠ tip (!b)) (hr : 0 < r) :
    (∀ c, run b t r ≠ tip c) ∧
      (if b then run b t r < t else t < run b t r) := by
  have hr' := r.property.2
  have ht := t.property.1
  have ht' := t.property.2
  change (0:ℝ) < r at hr
  cases b
  · have hu : (t:ℝ) ≠ 1 := fun e => h (Subtype.ext e)
    have hlt := lt_of_le_of_ne ht' hu
    constructor
    · intro c e
      have := congrArg Subtype.val e
      cases c <;> simp [run, tip] at this <;> nlinarith
    · change (t:ℝ) < (t:ℝ) + (1-t)*r/3
      nlinarith
  · have hu : (t:ℝ) ≠ 0 := fun e => h (Subtype.ext e)
    have hlt := lt_of_le_of_ne ht hu.symm
    constructor
    · intro c e
      have := congrArg Subtype.val e
      cases c <;> simp [run, tip] at this <;> nlinarith
    · change (t:ℝ) - t*r/3 < (t:ℝ)
      nlinarith

def arm (d : Dir A x) (r : I) : X := A.arc d.val.1 (run d.val.2 (base d) r)

lemma cont (d : Dir A x) : Continuous (arm d) := (A.cont _).comp (run_cont _ _)

@[simp] lemma start (d : Dir A x) : arm d 0 = x := by simp [arm, at_base]

lemma leaves (d : Dir A x) {r : I} (hr : 0 < r) : arm d r ≠ x := by
  intro eq
  obtain ⟨h,k⟩ := run_between (base_ne d) hr
  rcases (A.eq _ _ _ _).mp (eq.trans (at_base d).symm) with ht | ⟨b,c,hb,_⟩
  · rw [ht.2] at k
    split at k <;> exact lt_irrefl _ k
  · exact h b hb

lemma separate {t u r s : I} (ht : t ≠ tip true) (hu : u ≠ tip false)
    (hr : 0 < r) (hs : 0 < s)
    (h : t = u ∨ ∃ b c, t = tip b ∧ u = tip c) :
    run false t r ≠ run true u s := by
  rcases h with rfl|⟨b,c,rfl,rfl⟩
  · have h₁ : t < run false t r := (run_between (b := false) ht hr).2
    have h₂ : run true t s < t := (run_between (b := true) hu hs).2
    exact (h₂.trans h₁).ne'
  · cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false] at ht hu
    intro e
    have he := congrArg Subtype.val e
    simp [run, tip] at he
    linarith [r.property.2,s.property.2]

lemma apart {d e : Dir A x} {r s : I} (hr : 0 < r) (hs : 0 < s)
    (eq : arm d r = arm e s) : d = e := by
  rcases (A.eq _ _ _ _).mp eq with ⟨hi,ht⟩ | ⟨b,c,hb,_⟩
  · have h : base d = base e ∨ ∃ b c, base d = tip b ∧ base e = tip c := by
      rcases (A.eq _ _ _ _).mp ((at_base d).trans (at_base e).symm) with h | ⟨b,c,hb,hc,_⟩
      · exact .inl h.2
      · exact .inr ⟨b,c,hb,hc⟩
    have hd := base_ne d
    have he := base_ne e
    apply Subtype.ext
    refine Prod.ext hi ?_
    cases h₁ : d.val.2 <;> cases h₂ : e.val.2 <;> try rfl
    · rw [h₁,h₂] at ht
      rw [h₁] at hd
      rw [h₂] at he
      exact (separate hd he hr hs h ht).elim
    · rw [h₁,h₂] at ht
      rw [h₁] at hd
      rw [h₂] at he
      refine (separate he hd hs hr ?_ ht.symm).elim
      rcases h with h|⟨b,c,hb,hc⟩
      · exact .inl h.symm
      · exact .inr ⟨c,b,hc,hb⟩
  · exact ((run_between (base_ne d) hr).1 b hb).elim

lemma local_cover {i : Edge G} {t : I} (ht : A.arc i t = x) :
    ∀ᶠ u in 𝓝 t, A.arc i u ≠ x → ∃ d : Dir A x, A.arc i u ∈ range (arm d) := by
  have left : ∀ᶠ u in 𝓝 t, u < t → ∃ d : Dir A x, A.arc i u ∈ range (arm d) := by
    by_cases et : t = 0
    · exact Eventually.of_forall fun u h => (not_lt_of_ge (show (0:I) ≤ u from unitInterval.nonneg u) (et ▸ h)).elim
    let d : Dir A x := ⟨(i,true),t,ht,et⟩
    have lt : run true t 1 < t := (run_between (b := true) et zero_lt_one).2
    filter_upwards [Ioi_mem_nhds lt] with u hu hu'
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc' zero_le_one
      (run_cont true t).continuousOn (show u ∈ Icc (run true t 1) (run true t 0) from
        ⟨le_of_lt hu, by simpa using hu'.le⟩)
    refine ⟨d,r,?_⟩
    unfold arm
    rw [base_eq d t ht et]
    exact congrArg (A.arc i) hr
  have right : ∀ᶠ u in 𝓝 t, t < u → ∃ d : Dir A x, A.arc i u ∈ range (arm d) := by
    by_cases et : t = 1
    · exact Eventually.of_forall fun u h => (not_lt_of_ge (show u ≤ (1:I) from unitInterval.le_one u) (et ▸ h)).elim
    let d : Dir A x := ⟨(i,false),t,ht,et⟩
    have lt : t < run false t 1 := (run_between (b := false) et zero_lt_one).2
    filter_upwards [Iio_mem_nhds lt] with u hu hu'
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc zero_le_one
      (run_cont false t).continuousOn (show u ∈ Icc (run false t 0) (run false t 1) from
        ⟨by simpa using hu'.le, le_of_lt hu⟩)
    refine ⟨d,r,?_⟩
    unfold arm
    rw [base_eq d t ht et]
    exact congrArg (A.arc i) hr
  filter_upwards [left,right] with u l r h
  rcases lt_or_gt_of_ne (show u ≠ t by rintro rfl; contradiction) with h'|h'
  · exact l h'
  · exact r h'

variable [T2Space X]
lemma cover (A : Atlas X G) (x : X) :
    ∀ᶠ y in 𝓝 x, y ≠ x → ∃ d : Dir A x, y ∈ range (arm d) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, ∀ t ∈ A.arc i ⁻¹' {y},
      A.arc i t ≠ x → ∃ d : Dir A x, A.arc i t ∈ range (arm d) := by
    exact eventually_all.mpr fun i =>
      (A.cont i).isClosedMap.eventually_nhds_fiber x fun _ ht => local_cover ht
  filter_upwards [h] with y hy
  obtain ⟨i,t,rfl⟩ := A.onto y
  exact hy i t rfl

variable {B : Atlas X H}

omit [T2Space X] in
lemma unique {d e : Dir A x} {y : X} (h : y ≠ x) (hd : y ∈ range (arm d))
    (he : y ∈ range (arm e)) : d = e := by
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨s,eq⟩ := he
  apply apart _ _ eq.symm
  · exact unitInterval.pos_iff_ne_zero.mpr (by rintro rfl; exact h (start d))
  · exact unitInterval.pos_iff_ne_zero.mpr (by rintro rfl; exact h (eq.symm.trans (start e)))

-- A sufficiently short punctured arm is connected and lies in one of any
-- other atlas's closed arms, which away from the centre are pairwise disjoint.
lemma follows (d : Dir A x) (B : Atlas X H) :
    ∃ e : Dir B x, ∀ᶠ r in 𝓝 (0:I), arm d r ∈ range (arm e) := by
  have ht : Tendsto (arm d) (𝓝 0) (𝓝 x) := by simpa using (cont d).tendsto 0
  obtain ⟨a,ha,h⟩ := exists_Ico_subset_of_mem_nhds (ht.eventually (cover B x))
    ⟨(1:I),zero_lt_one⟩
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hc : ∀ r ∈ Ioo (0:I) a, ∃ e : Dir B x, arm d r ∈ range (arm e) :=
    fun r hr => h (show r ∈ Ico (0:I) a from ⟨hr.1.le,hr.2⟩) (leaves d hr.1)
  obtain ⟨e,he⟩ := hc b ⟨hb,hba⟩
  refine ⟨e,?_⟩
  let C : Dir B x → Set I := fun k => arm d ⁻¹' range (arm k)
  have closed (k) : IsClosed (C k) := (isCompact_range (cont k)).isClosed.preimage (cont d)
  let T := ⋃ k : {k : Dir B x // k ≠ e}, C k.val
  have closedT : IsClosed T := isClosed_iUnion_of_finite fun k => closed k.val
  have cov : Ioo (0:I) a ⊆ C e ∪ T := by
    intro r hr
    obtain ⟨k,hk⟩ := hc _ hr
    by_cases eq : k = e
    · subst k; exact .inl hk
    · exact .inr (mem_iUnion.mpr ⟨⟨k,eq⟩,hk⟩)
  filter_upwards [Iio_mem_nhds ha] with r hr
  by_cases h0 : r = 0
  · exact ⟨0,by rw [h0,start,start]⟩
  have hm : r ∈ Ioo (0:I) a := ⟨unitInterval.pos_iff_ne_zero.mpr h0,hr⟩
  rcases cov hm with hm'|hm'
  · exact hm'
  · obtain ⟨s,hs,hs₁,hs₂⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo
      _ _ (closed e) closedT cov ⟨b,⟨hb,hba⟩,he⟩ ⟨r,hm,hm'⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hs₂
    exact (k.property (unique (leaves d hs.1) hk hs₁)).elim

lemma returns {d : Dir A x} {e : Dir B x} {d' : Dir A x}
    (h : ∀ᶠ r in 𝓝 (0:I), arm d r ∈ range (arm e))
    (k : ∀ᶠ s in 𝓝 (0:I), arm e s ∈ range (arm d')) : d = d' := by
  have near := (cont e).isClosedMap.eventually_nhds_fiber
    (p := fun s => arm e s ∈ range (arm d')) x (by
      intro s hs
      have eq : s = 0 := by
        by_contra hn
        exact leaves e (unitInterval.pos_iff_ne_zero.mpr hn) hs
      rwa [eq])
  have ht : Tendsto (arm d) (𝓝 0) (𝓝 x) := by simpa using (cont d).tendsto 0
  obtain ⟨a,ha,h'⟩ := exists_Ico_subset_of_mem_nhds (h.and (ht.eventually near))
    ⟨(1:I),zero_lt_one⟩
  obtain ⟨r,hr,hra⟩ := exists_between ha
  obtain ⟨hm,hn⟩ := h' (show r ∈ Ico (0:I) a from ⟨hr.le,hra⟩)
  obtain ⟨s,hs⟩ := hm
  exact unique (leaves d hr) ⟨r,rfl⟩ (hs ▸ hn s hs)

lemma card_dir (A : Atlas X G) (B : Atlas X H) (x : X) :
    Nat.card (Dir A x) = Nat.card (Dir B x) := by
  choose f hf using fun d : Dir A x => follows d B
  choose g hg using fun e : Dir B x => follows e A
  exact Nat.card_congr (⟨f,g,fun d => (returns (hf d) (hg _)).symm,
    fun e => (returns (hg e) (hf _)).symm⟩ : Dir A x ≃ Dir B x)

section Counting
omit [T2Space X]

def endPt (A : Atlas X G) (d : Dart G) := A.arc d.1 (tip d.2)

lemma tip_inj : Function.Injective tip := by
  intro b c h
  cases b <;> cases c <;> simp_all [tip]

lemma same_end (A : Atlas X G) (d e : Dart G) :
    endPt A d = endPt A e ↔ tag G d = tag G e := by
  rw [endPt, endPt, A.eq]
  constructor
  · rintro (⟨h,k⟩ | ⟨b,c,hb,hc,h⟩)
    · exact congrArg (tag G) (Prod.ext h (tip_inj k))
    · rwa [← tip_inj hb,← tip_inj hc] at h
  · exact fun h => .inr ⟨_,_,rfl,rfl,h⟩

lemma at_vertex (A : Atlas X G) (d : Dart G) :
    Nat.card (Dir A (endPt A d)) = degree G (tag G d) := by
  let S := Finset.univ.filter fun e => tag G e = tag G d
  have h (e : Dart G) :
      (∃ t, A.arc e.1 t = endPt A d ∧ t ≠ tip (!e.2)) ↔ e ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,← same_end A]
    constructor
    · rintro ⟨t,ht,ne⟩
      have et : t = tip e.2 := by
        have eq : A.arc e.1 t = A.arc d.1 (tip d.2) := ht
        obtain ⟨b,rfl⟩ : ∃ b, t = tip b := by
          rcases (A.eq _ _ _ _).mp eq with h'|⟨b,c,hb,_⟩
          · exact ⟨_,h'.2⟩
          · exact ⟨b,hb⟩
        cases he : e.2 <;> rw [he] at ne <;> cases b <;> simp_all
      rw [et] at ht
      exact ht
    · intro he
      refine ⟨tip e.2,he,fun h' => ?_⟩
      have h'' := tip_inj h'
      cases h₁ : e.2 <;> simp [h₁] at h''
  exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (Nat.card_coe_set_eq (S : Set (Dart G))
    |>.trans (Set.ncard_coe_finset S))

lemma inside (A : Atlas X G) (i : Edge G) (t : I) (ht : ∀ b, t ≠ tip b) :
    Nat.card (Dir A (A.arc i t)) = 2 := by
  let f : Bool → Dir A (A.arc i t) := fun b => ⟨(i,b),t,rfl,ht _⟩
  have h : Function.Bijective f := by
    constructor
    · exact fun _ _ eq => congrArg (fun d : Dir A (A.arc i t) => d.val.2) eq
    · intro d
      refine ⟨d.val.2,Subtype.ext (Prod.ext ?_ rfl)⟩
      rcases (A.eq _ _ _ _).mp (at_base d) with h'|⟨b,c,_,hc,_⟩
      · exact h'.1.symm
      · exact (ht c hc).elim
  rw [← Nat.card_congr (Equiv.ofBijective f h)]
  simp

lemma count_eq (A : Atlas X G) (n : ℕ) (hn : n ≠ 2) :
    count G n = Nat.card {x : X // Nat.card (Dir A x) = n} := by
  let S := (labels G).filter fun v => degree G v = n
  have h (v : ↥S) : ∃ d : Dart G, tag G d = v.val :=
    (Finset.mem_image.mp (Finset.mem_filter.mp v.property).1).imp fun _ h => h.2
  choose d hd using h
  let f : ↥S → {x : X // Nat.card (Dir A x) = n} := fun v =>
    ⟨endPt A (d v),by rw [at_vertex,hd]; exact (Finset.mem_filter.mp v.property).2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro v w eq
      have h' := (same_end A (d v) (d w)).mp (congrArg Subtype.val eq)
      rw [hd,hd] at h'
      exact Subtype.ext h'
    · rintro ⟨y,hy⟩
      obtain ⟨i,t,rfl⟩ := A.onto y
      by_cases hv : ∃ b, t = tip b
      · obtain ⟨b,rfl⟩ := hv
        let e : Dart G := (i,b)
        have he : degree G (tag G e) = n := (at_vertex A e).symm.trans hy
        let v : ↥S := ⟨tag G e,Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,he⟩⟩
        exact ⟨v,Subtype.ext ((same_end A (d v) e).mpr (hd v))⟩
      · exact (hn (hy.symm.trans (inside A i t (not_exists.mp hv)))).elim
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  rfl
end Counting

omit [T2Space X] in
theorem invariant [T2Space Y] (A : Atlas X G) (B : Atlas Y H) (e : X ≃ₜ Y)
    (n : ℕ) (hn : n ≠ 2) : count G n = count H n := by
  let C : Atlas Y G := {
    arc := fun i t => e (A.arc i t)
    cont := fun i => e.continuous.comp (A.cont i)
    onto := fun y => by
      obtain ⟨i,t,ht⟩ := A.onto (e.symm y)
      exact ⟨i,t,by simp [ht]⟩
    eq := fun i t j u => e.injective.eq_iff.trans (A.eq i t j u) }
  rw [count_eq C n hn, count_eq B n hn]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by rw [card_dir C B y])

end
end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Valence
