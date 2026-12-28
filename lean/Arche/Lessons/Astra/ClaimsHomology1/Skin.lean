import Arche.Lessons.Astra.ClaimsHomology1.Handles

namespace Arche.Lessons.Astra.ClaimsHomology1.Skin

open Ball Handles Set Filter Topology

private lemma closedAll {p : X → Fin 3 → Prop} (h : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∀ i, p x i} := by rw [Set.ofPred_forall]; exact isClosed_iInter h

private lemma openAll {p : X → Fin 3 → Prop} (h : ∀ i, IsOpen {x | p x i}) :
    IsOpen {x | ∀ i, p x i} := by rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite h

def deep (a : ℝ) (x : X) :=
  (a < |x 0| ∧ a < |x 1|) ∨ (a < |x 0| ∧ a < |x 2|) ∨ (a < |x 1| ∧ a < |x 2|)

lemma closed (a : ℝ) : IsClosed (wood a) := by
  have h (i : Fin 3) : IsClosed {x : X | a ≤ |x i|} := isClosed_le continuous_const (by fun_prop)
  exact (closedAll (p := fun x i => |x i| ≤ 1) (fun _ => isClosed_le (by fun_prop) continuous_const)).inter
    (((h 0).inter (h 1)).union (((h 0).inter (h 2)).union ((h 1).inter (h 2))))

lemma strict {a : ℝ} (ha : 0 < a) {x : X} :
    x ∈ interior (wood a) ↔ (∀ i, |x i| < 1) ∧ deep a x := by
  constructor
  · intro hx
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    have h : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ wood a :=
      hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hx))
    obtain ⟨t,ht,htx⟩ := h.exists_gt
    obtain ⟨r,hr,hrx,hr'⟩ := (h.and (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))).exists_lt
    constructor
    · intro i
      have hti := htx.1 i
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by linarith : 0 < t)] at hti
      by_contra! hle
      nlinarith
    · have hri (i : Fin 3) (hi : a ≤ |(r • x) i|) : a < |x i| := by
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr'] at hi
        nlinarith [abs_nonneg (x i)]
      rcases hrx.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨hri _ h₁,hri _ h₂⟩
      · exact Or.inr (Or.inl ⟨hri _ h₁,hri _ h₂⟩)
      · exact Or.inr (Or.inr ⟨hri _ h₁,hri _ h₂⟩)
  · intro hx
    have h (i : Fin 3) : IsOpen {x : X | a < |x i|} := isOpen_lt continuous_const (by fun_prop)
    have ho : IsOpen {y : X | (∀ i, |y i| < 1) ∧ deep a y} :=
      (openAll (p := fun x i => |x i| < 1) (fun _ => isOpen_lt (by fun_prop) continuous_const)).inter
        (((h 0).inter (h 1)).union (((h 0).inter (h 2)).union ((h 1).inter (h 2))))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.mem_nhds hx] with y hy
    refine ⟨fun i => (hy.1 i).le,?_⟩
    rcases hy.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.le,h₂.le⟩
    · exact Or.inr (Or.inl ⟨h₁.le,h₂.le⟩)
    · exact Or.inr (Or.inr ⟨h₁.le,h₂.le⟩)

lemma closedBlock (a : ℝ) (s : Sign) : IsClosed (block a s) := by
  have eq : block a s = wood a ∩ {x | ∀ i, 0 ≤ Ball.flip s x i} := Set.ext fun _ => mem_block
  rw [eq]
  exact (closed a).inter (closedAll (p := fun x i => 0 ≤ Ball.flip s x i) fun i =>
    isClosed_le continuous_const ((continuous_apply i).comp (cont_flip s)))

lemma cut {a : ℝ} {x : X} {s : Sign} (hx : x ∈ block a s) {i : Fin 3} (hi : x i = 0) :
    x ∈ frontier (block a s) := by
  refine ⟨subset_closure hx,fun h => ?_⟩
  let f (t : ℝ) : X := Ball.flip s (fun j => Ball.flip s x j + t)
  have hc : Continuous f := (cont_flip s).comp (by fun_prop)
  have h0 : f 0 = x := by simp [f,Ball.flip_flip]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, f t ∈ block a s :=
    hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by rwa [h0]))
  obtain ⟨t,ht,htx⟩ := hev.exists_lt
  have hn := (mem_block.mp htx).2 i
  simp only [f,Ball.flip_flip] at hn
  simp [Ball.flip,hi] at hn
  linarith

theorem on_spheres (a : ℝ) (e : Bridge) :
    disc a e ⊆ frontier (block a (src e)) ∩ frontier (block a (dst e)) := by
  intro x hx
  have hi : x (axis e) = 0 := hx.2
  rw [← attach] at hx
  exact ⟨cut hx.1 hi, cut hx.2 hi⟩

def openDisc (a : ℝ) (e : Bridge) : Set X :=
  {x | x ∈ disc a e ∧ ∀ j, j ≠ axis e → |x j| ∈ Ioo a 1}

lemma puncture {a : ℝ} (ha : 0 < a) {x : X} {e : Bridge} (hx : x ∈ disc a e) :
    x ∈ interior (wood a) ↔ x ∈ openDisc a e := by
  have hi : x (axis e) = 0 := hx.2
  rw [strict ha]
  constructor
  · intro h
    refine ⟨hx,fun j hj => ⟨?_,h.1 j⟩⟩
    have k := h.2
    unfold deep at k
    generalize axis e = i at hi hj
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj |
      (simp at hi ⊢; simp [hi,ha.not_gt] at k; tauto)
  · rintro ⟨_,h⟩
    constructor
    · intro i
      by_cases he : i = axis e
      · simp [he,hi]
      exact (h i he).2
    · generalize axis e = i at h
      fin_cases i
      · exact Or.inr (Or.inr ⟨(h 1 (by decide)).1,(h 2 (by decide)).1⟩)
      · exact Or.inr (Or.inl ⟨(h 0 (by decide)).1,(h 2 (by decide)).1⟩)
      · exact Or.inl ⟨(h 0 (by decide)).1,(h 1 (by decide)).1⟩

theorem surface {a : ℝ} (ha : 0 < a) :
    frontier (wood a) = (⋃ s, frontier (block a s)) \ ⋃ e, openDisc a e := by
  ext x
  rw [frontier,(closed a).closure_eq]
  constructor
  · rintro ⟨hw,hn⟩
    rw [cover] at hw
    obtain ⟨s,hs⟩ := mem_iUnion.mp hw
    refine ⟨mem_iUnion.mpr ⟨s,subset_closure hs,fun h => hn ?_⟩,?_⟩
    · exact interior_mono (show block a s ⊆ wood a from fun _ hy => (mem_block.mp hy).1) h
    · intro h
      obtain ⟨e,he⟩ := mem_iUnion.mp h
      exact hn ((puncture ha he.1).mpr he)
  · rintro ⟨hb,hn⟩
    obtain ⟨s,hs⟩ := mem_iUnion.mp hb
    rw [frontier,(closedBlock _ _).closure_eq] at hs
    have h := mem_block.mp hs.1
    refine ⟨h.1,fun hw => ?_⟩
    by_cases hz : ∃ i, x i = 0
    · obtain ⟨i,hi⟩ := hz
      let t := Function.update s i (!(s i))
      have ht : x ∈ block a t := by
        refine mem_block.mpr ⟨h.1,fun j => ?_⟩
        by_cases hj : j = i
        · simp [Ball.flip,hj,hi]
        simpa only [Ball.flip,t,Function.update_of_ne hj] using h.2 j
      have hst : s ≠ t := fun he => by
        have k := congrFun he i
        simp [t] at k
      obtain ⟨e,he,_⟩ := exhaustive ha hst hs.1 ht
      exact hn (mem_iUnion.mpr ⟨e,(puncture ha he).mp hw⟩)
    · have hp : ∀ i, 0 < Ball.flip s x i := by
        intro i
        apply lt_of_le_of_ne (h.2 i)
        have hne : x i ≠ 0 := fun he => hz ⟨i,he⟩
        unfold Ball.flip
        split <;> simp [hne,Ne.symm hne]
      have ho : IsOpen {y | ∀ i, 0 < Ball.flip s y i} :=
        openAll fun i => isOpen_lt continuous_const ((continuous_apply i).comp (cont_flip s))
      apply hs.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp hw,ho.mem_nhds hp] with y hy hy'
      exact mem_block.mpr ⟨hy,fun i => (hy' i).le⟩

end Arche.Lessons.Astra.ClaimsHomology1.Skin
