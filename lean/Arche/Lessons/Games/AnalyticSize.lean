import Arche.Lessons.Games.Suslin

namespace Arche.Lessons.Games.AnalyticSize
open Set MeasureTheory Hierarchy Function PiNat Cardinal

variable {X : Type*} [TopologicalSpace X]

/-- The finite sequence `y|n` is large if `f [y|n]` is not countable. A finite sequence is given by
an infinite sequence `y` and a length `n`. -/
def Large (f : N → X) (s : N × ℕ) : Prop := ¬ (f '' cylinder s.1 s.2).Countable

omit [TopologicalSpace X] in
/-- All but countably many points of `X` that are values of `f` at a point `z` are values at a point
all of whose beginnings are large. -/
lemma few (f : N → X) : ∃ C : Set X, C.Countable ∧ ∀ z, f z ∉ C → ∀ n, Large f (z,n) := by
  let D := fun l : List ℕ => f '' {y | res y l.length = l}
  refine ⟨⋃ l ∈ {l | (D l).Countable},D l,(to_countable _).biUnion fun l h => h,fun z hz n h => ?_⟩
  have e : D (res z n) = f '' cylinder z n := by
    simp only [D,cylinder_eq_res,res_length]
  exact hz (mem_biUnion (show res z n ∈ {l | (D l).Countable} by rw [mem_ofPred_eq,e]; exact h)
    (by rw [e]; exact mem_image_of_mem f (self_mem_cylinder z n)))

/-- Step 1. Each large finite sequence has two large proper extensions such that the closures of
their images are disjoint. -/
lemma step1 [T25Space X] {f : N → X} (hf : Continuous f) (s : {s // Large f s}) :
    ∃ c : Bool → {s // Large f s}, (∀ i, (c i).val.1 ∈ cylinder s.val.1 s.val.2 ∧
      s.val.2 < (c i).val.2) ∧
      Disjoint (closure (f '' cylinder (c false).val.1 (c false).val.2))
        (closure (f '' cylinder (c true).val.1 (c true).val.2)) := by
  obtain ⟨⟨x,n⟩,large⟩ := s
  obtain ⟨C,hC,good⟩ := few f
  have two : (f '' cylinder x n \ C).Nontrivial := by
    rw [← not_subsingleton_iff]
    intro h
    exact large ((h.countable.union hC).mono fun p hp => by
      by_cases k : p ∈ C
      · exact .inr k
      · exact .inl ⟨hp,k⟩)
  obtain ⟨_,⟨⟨y,hy,rfl⟩,gy⟩,_,⟨⟨z,hz,rfl⟩,gz⟩,ne⟩ := two
  obtain ⟨U,yU,oU,V,zV,oV,dis⟩ := exists_open_nhds_disjoint_closure ne
  obtain ⟨i,hi⟩ := Suslin.near hf oU yU
  obtain ⟨j,hj⟩ := Suslin.near hf oV zV
  let m := max (max i j) (n+1)
  refine ⟨fun b => bif b then ⟨(z,m),good z gz m⟩ else ⟨(y,m),good y gy m⟩,?_,?_⟩
  · rintro (_|_)
    · exact ⟨hy,show n < m by omega⟩
    · exact ⟨hz,show n < m by omega⟩
  · exact dis.mono (closure_mono (hi m (by omega))) (closure_mono (hj m (by omega)))

/-- Step 2. A continuous map `h` from the sequences of zeros and ones to `𝒩` with `f ∘ h`
injective. -/
lemma step2 [T25Space X] {f : N → X} (hf : Continuous f) (large : ¬ (range f).Countable) :
    ∃ h : (ℕ → Bool) → N, Continuous h ∧ Injective (f ∘ h) := by
  choose c ext dis using step1 hf
  let u : List Bool → {s // Large f s} :=
    List.rec ⟨(0,0),by simpa [Large] using large⟩ fun i _ p => c p i
  let y := fun v n => (u (res v n)).val.1
  let m := fun v n => (u (res v n)).val.2
  have grow (v n) : y v (n+1) ∈ cylinder (y v n) (m v n) ∧ m v n < m v (n+1) :=
    ext (u (res v n)) (v n)
  have long (v n) : n ≤ m v n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact ih.trans_lt (grow v n).2
  have chain (v) (a b : ℕ) (h : a ≤ b) : ∀ i < m v a, y v b i = y v a i := by
    induction b, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ b h ih =>
      have up : m v a ≤ m v b := by
        clear ih
        induction b, h using Nat.le_induction with
        | base => exact le_rfl
        | succ b _ ih => exact ih.trans (grow v b).2.le
      exact fun i hi => (mem_cylinder_iff.mp (grow v b).1 i (hi.trans_le up)).trans (ih i hi)
  let h := fun v i => y v (i+1) i
  have mem (v n) : h v ∈ cylinder (y v n) (m v n) := mem_cylinder_iff.mpr fun i hi => by
    rcases le_total n (i+1) with k|k
    · exact chain v n (i+1) k i hi
    · exact (chain v (i+1) n k i (long v (i+1))).symm
  refine ⟨h,continuous_pi fun i => continuous_iff_continuousAt.mpr fun v => ?_,?_⟩
  · refine (continuousAt_const (y := h v i)).congr ?_
    filter_upwards [(isOpen_cylinder _ v (i+1)).mem_nhds (self_mem_cylinder v (i+1))] with w hw
    rw [cylinder_eq_res] at hw
    change y v (i+1) i = y w (i+1) i
    simp only [y]
    rw [show res w (i+1) = res v (i+1) from hw]
  intro v w e
  have same (n : ℕ) : res v n = res w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a := subset_closure (mem_image_of_mem f (mem v (n+1)))
      have b := subset_closure (mem_image_of_mem f (mem w (n+1)))
      rw [show f (h v) = f (h w) from e] at a
      simp only [y,m,res_succ,ih] at a b
      rw [res_succ,res_succ,ih]
      have d := disjoint_left.mp (dis (u (res w n)))
      cases hv : v n <;> cases hw : w n <;> rw [hv] at a <;> rw [hw] at b
      · exact (d a b).elim
      · exact (d b a).elim
  exact res_injective (funext same)

/-- `logic.games.analytic-size.proof`. An uncountable analytic subset `A` of a Polish space contains
the image of a continuous injective map from the space of sequences of zeros and ones, and there is
a bijection from `A` to `ℝ`. -/
theorem analyticSize (X : Type*) [TopologicalSpace X] [PolishSpace X] (A : Set X)
    (hA : AnalyticSet A) (unc : ¬ A.Countable) :
    (∃ g : (ℕ → Bool) → A, Continuous g ∧ Injective g) ∧ Nonempty (A ≃ ℝ) := by
  rw [AnalyticSet] at hA
  rcases hA with rfl|⟨f,hf,rfl⟩
  · exact (unc countable_empty).elim
  obtain ⟨h,hc,inj⟩ := step2 hf unc
  let g : (ℕ → Bool) → range f := fun v => ⟨f (h v),mem_range_self _⟩
  have hg : Injective g := fun v w e => inj (congrArg Subtype.val e)
  refine ⟨⟨g,(hf.comp hc).subtype_mk _,hg⟩,?_⟩
  obtain ⟨a⟩ : Nonempty (ℝ ≃ (ℕ → Bool)) := Cardinal.eq.mp (by simp [mk_real])
  obtain ⟨b⟩ : Nonempty (N ≃ ℝ) := Cardinal.eq.mp (by simp [mk_real])
  have back := injective_surjInv (rangeFactorization_surjective (f := f))
  obtain ⟨k,hk⟩ := Embedding.schroeder_bernstein (b.injective.comp back) (hg.comp a.injective)
  exact ⟨Equiv.ofBijective k hk⟩

end Arche.Lessons.Games.AnalyticSize
