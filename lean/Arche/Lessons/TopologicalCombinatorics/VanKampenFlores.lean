import Arche.Lessons.TopologicalCombinatorics.Radon
import Mathlib.Topology.TietzeExtension

/-! comb.topological.van-kampen-flores.proof: one more coordinate keeps the points in the
skeleton. -/

noncomputable section
open Set Metric
namespace Arche.Lessons.TopologicalCombinatorics.VanKampenFlores
open Shared

/-- The union of the faces of dimension at most `d`, those with at most `d + 1` corners. -/
def skeleton (d n : ℕ) : Set (Fin n → ℝ) := ⋃ (s : Finset (Fin n)) (_ : s.card ≤ d+1), face s

lemma mem_skeleton {d n : ℕ} {x : Fin n → ℝ} :
    x ∈ skeleton d n ↔ ∃ s : Finset (Fin n), s.card ≤ d+1 ∧ x ∈ face s := by simp [skeleton]

lemma isClosed_skeleton (d n : ℕ) : IsClosed (skeleton d n) :=
  isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun _ => isClosed_face s

/-- The smallest face that contains a point. -/
lemma face_inter {n : ℕ} {s t : Finset (Fin n)} {x : Fin n → ℝ} (hs : x ∈ face s)
    (ht : x ∈ face t) : x ∈ face (s ∩ t) := by
  refine ⟨hs.1, fun i hi => ?_⟩
  by_cases h : i ∈ s
  · exact ht.2 i fun a => hi (Finset.mem_inter.mpr ⟨h,a⟩)
  · exact hs.2 i h

/-- Step 1. A continuation `F` of `f` and two points of disjoint faces with the same value of
`F` and the same distance from the skeleton. -/
lemma larger {d : ℕ} {f : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ}
    (cf : ContinuousOn f (skeleton d (2*d+3))) :
    ∃ F : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ, Continuous F ∧ EqOn F f (skeleton d (2*d+3)) ∧
      ∃ s t : Finset (Fin (2*d+3)), Disjoint s t ∧ ∃ x ∈ face s, ∃ y ∈ face t, F x = F y ∧
        infDist x (skeleton d (2*d+3)) = infDist y (skeleton d (2*d+3)) := by
  let K := skeleton d (2*d+3)
  have ext (i : Fin (2*d)) : ∃ g : C(Fin (2*d+3) → ℝ, ℝ), ∀ x ∈ K, g x = f x i := by
    let f' : C(K, ℝ) := ⟨fun x => f x.val i,
      (continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.mp cf)⟩
    obtain ⟨g,hg⟩ := f'.exists_restrict_eq (isClosed_skeleton d _)
    exact ⟨g, fun x hx => congrArg (fun u : C(K, ℝ) => u ⟨x,hx⟩) hg⟩
  choose g hg using ext
  let F : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ := fun x i => g i x
  have cF : Continuous F := continuous_pi fun i => (g i).continuous
  let G : (Fin ((2*d+1)+2) → ℝ) → Fin (2*d+1) → ℝ := fun x => Fin.snoc (F x) (infDist x K)
  have cG : Continuous G := by
    refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa [G] using continuous_infDist_pt K
    | cast i => simpa [G] using (g i).continuous
  obtain ⟨s,t,dis,_,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := Radon.radon (by omega) G cG.continuousOn
  have e : G x = G y := ex.trans ey.symm
  refine ⟨F, cF, fun x hx => funext fun i => hg i x hx, s, t, dis, x, hx, y, hy, ?_, ?_⟩
  · ext i
    simpa [G] using congrFun e i.castSucc
  · simpa [G] using congrFun e (Fin.last _)

/-- Step 2. If one of the two faces is small, both points lie in disjoint faces of the
skeleton. -/
lemma both {d n : ℕ} {s t : Finset (Fin n)} (dis : Disjoint s t) (small : s.card ≤ d+1)
    {x y : Fin n → ℝ} (hx : x ∈ face s) (hy : y ∈ face t)
    (e : infDist x (skeleton d n) = infDist y (skeleton d n)) :
    x ∈ skeleton d n ∧ y ∈ skeleton d n ∧
      ∃ t', Disjoint s t' ∧ t'.card ≤ d+1 ∧ y ∈ face t' := by
  have xK : x ∈ skeleton d n := mem_skeleton.mpr ⟨s,small,hx⟩
  have yK : y ∈ skeleton d n := by
    rw [(isClosed_skeleton d n).mem_iff_infDist_zero ⟨x,xK⟩, ← e]
    exact infDist_zero_of_mem xK
  obtain ⟨u,hu,yu⟩ := mem_skeleton.mp yK
  exact ⟨xK, yK, t ∩ u, dis.mono_right Finset.inter_subset_left,
    (Finset.card_le_card Finset.inter_subset_right).trans hu, face_inter hy yu⟩

/-- comb.topological.van-kampen-flores.proof, the first part of the statement: for a continuous map from the skeleton of
dimension `d` of a simplex with `2d + 3` corners to `ℝ^{2d}` there are two disjoint faces of the
skeleton whose images meet. -/
theorem vanKampenFlores {d : ℕ} (_hd : 1 ≤ d) (f : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ)
    (cf : ContinuousOn f (skeleton d (2*d+3))) :
    ∃ s t : Finset (Fin (2*d+3)), Disjoint s t ∧ s.card ≤ d+1 ∧ t.card ≤ d+1 ∧
      (f '' face s ∩ f '' face t).Nonempty := by
  obtain ⟨F,_,eF,s,t,dis,x,hx,y,hy,e,r⟩ := larger cf
  have count : s.card + t.card ≤ 2*d+3 := by
    rw [← Finset.card_union_of_disjoint dis]
    simpa using Finset.card_le_univ (s ∪ t)
  rcases (by omega : s.card ≤ d+1 ∨ t.card ≤ d+1) with small|small
  · obtain ⟨xK,yK,t',dis',ct,hy'⟩ := both dis small hx hy r
    refine ⟨s, t', dis', small, ct, f x, ⟨x,hx,rfl⟩, ⟨y,hy',?_⟩⟩
    rw [← eF xK, ← eF yK, e]
  · obtain ⟨yK,xK,s',dis',cs,hx'⟩ := both dis.symm small hy hx r.symm
    refine ⟨s', t, dis'.symm, cs, small, f x, ⟨x,hx',rfl⟩, ⟨y,hy,?_⟩⟩
    rw [← eF xK, ← eF yK, e]

/-! The case `d = 1` for curves. -/

/-- A point of an edge lies in no other edge, unless it is a corner. -/
lemma edges {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l) {x : Fin n → ℝ}
    (h : x ∈ face {i,j}) (h' : x ∈ face {k,l}) :
    (i = k ∧ j = l) ∨ ∃ m, x = Pi.single m 1 ∧ (m = i ∨ m = j) ∧ (m = k ∨ m = l) := by
  classical
  by_cases e : i = k ∧ j = l
  · exact Or.inl e
  right
  have a := face_inter h h'
  obtain ⟨m,hm⟩ := face_nonempty a
  have only : ({i,j} : Finset (Fin n)) ∩ {k,l} ⊆ {m} := by
    intro p hp
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp hm ⊢
    simp only [Fin.ext_iff, Fin.lt_def] at *
    omega
  have b := face_mono only a
  have hm := Finset.mem_inter.mp hm
  refine ⟨m, ?_, by simpa using hm.1, by simpa using hm.2⟩
  have z (p) (hp : p ≠ m) : x p = 0 := b.2 p (by simpa using hp)
  have one : x m = 1 := by rw [← b.1.2, Finset.sum_eq_single m (fun p _ hp => z p hp) (by simp)]
  ext p
  by_cases hp : p = m
  · rw [hp, one, Pi.single_eq_same]
  · rw [z p hp, Pi.single_eq_of_ne hp]

/-- comb.topological.van-kampen-flores.proof, the last part of the statement: if five points of
the plane are joined pairwise by curves, two of the curves without a common end meet. So the
complete graph with five vertices cannot be drawn in the plane without crossings. -/
theorem fivePoints (p : Fin 5 → Fin 2 → ℝ) (γ : Fin 5 → Fin 5 → ℝ → Fin 2 → ℝ)
    (cγ : ∀ i j, i < j → ContinuousOn (γ i j) (Icc 0 1))
    (start : ∀ i j, i < j → γ i j 0 = p i) (finish : ∀ i j, i < j → γ i j 1 = p j) :
    ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
      (γ i j '' Icc 0 1 ∩ γ k l '' Icc 0 1).Nonempty := by
  classical
  have corner {i j m : Fin 5} (hij : i < j) (hm : m = i ∨ m = j) :
      γ i j ((Pi.single m 1 : Fin 5 → ℝ) j) = p m := by
    rcases hm with rfl|rfl
    · rw [Pi.single_eq_of_ne hij.ne', start _ _ hij]
    · rw [Pi.single_eq_same, finish _ _ hij]
  -- the map on the skeleton
  let f (x : Fin 5 → ℝ) : Fin 2 → ℝ :=
    if h : ∃ q : Fin 5 × Fin 5, q.1 < q.2 ∧ x ∈ face {q.1,q.2} then
      γ h.choose.1 h.choose.2 (x h.choose.2) else 0
  have val {i j} (hij : i < j) {x} (hx : x ∈ face {i,j}) : f x = γ i j (x j) := by
    have h : ∃ q : Fin 5 × Fin 5, q.1 < q.2 ∧ x ∈ face {q.1,q.2} := ⟨(i,j),hij,hx⟩
    simp only [f, dite_eq_left h]
    obtain ⟨lt,hx'⟩ := h.choose_spec
    rcases edges lt hij hx' hx with ⟨a,b⟩|⟨m,rfl,a,b⟩
    · rw [a, b]
    · rw [corner lt a, corner hij b]
  have unit {i j : Fin 5} {x} (hx : x ∈ face {i,j}) : x j ∈ Icc (0:ℝ) 1 :=
    ⟨hx.1.1 j, by rw [← hx.1.2]; exact Finset.single_le_sum (fun i _ => hx.1.1 i) (Finset.mem_univ j)⟩
  have extend (s : Finset (Fin 5)) (u : Finset (Fin 5)) (sub : s ⊆ u) (cs : s.card ≤ 2)
      (cu : 2 ≤ u.card) : ∃ i j, i < j ∧ s ⊆ {i,j} ∧ ({i,j} : Finset (Fin 5)) ⊆ u := by
    obtain ⟨e,se,eu,ce⟩ := Finset.exists_subsuperset_card_eq sub cs cu
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp ce
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,se,eu⟩
    · exact ⟨j,i,l,by rwa [Finset.pair_comm],by rwa [Finset.pair_comm]⟩
  have cf : ContinuousOn f (skeleton 1 5) := by
    have eq : skeleton 1 5 = ⋃ q : {q : Fin 5 × Fin 5 // q.1 < q.2}, face {q.val.1,q.val.2} := by
      ext x
      rw [mem_skeleton, mem_iUnion]
      constructor
      · rintro ⟨s,cs,hx⟩
        obtain ⟨i,j,l,sub,_⟩ := extend s Finset.univ (Finset.subset_univ _) cs (by simp)
        exact ⟨⟨(i,j),l⟩, face_mono sub hx⟩
      · rintro ⟨q,hx⟩
        exact ⟨_, Finset.card_le_two, hx⟩
    rw [eq]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun q => isClosed_face _) fun q => ?_
    exact ((cγ _ _ q.2).comp (continuous_apply _).continuousOn fun x hx => unit hx).congr
      fun x hx => val q.2 hx
  obtain ⟨s,t,dis,cs,ct,_,⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩ := vanKampenFlores (d := 1) le_rfl f cf
  -- enlarge the two faces to edges
  obtain ⟨i,j,l,sub,away⟩ := extend s tᶜ (Finset.subset_compl_iff_disjoint_right.mpr dis) cs (by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  obtain ⟨k,m,l',sub',away'⟩ := extend t ({i,j} : Finset (Fin 5))ᶜ
    (Finset.subset_compl_comm.mp away) ct (by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair l.ne]; norm_num)
  have hk := away' (Finset.mem_insert_self k _)
  have hm := away' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk hm
  have hx := face_mono sub hx
  have hy := face_mono sub' hy
  refine ⟨i, j, k, m, l, l', Ne.symm hk.1, Ne.symm hm.1, Ne.symm hk.2, Ne.symm hm.2, f x,
    ⟨x j, unit hx, (val l hx).symm⟩, ⟨y m, unit hy, ?_⟩⟩
  rw [← val l' hy, e]

/-- comb.topological.van-kampen-flores.proof: both parts of the statement. -/
theorem statement :
    (∀ d : ℕ, 1 ≤ d → ∀ f : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ,
      ContinuousOn f (skeleton d (2*d+3)) →
      ∃ s t : Finset (Fin (2*d+3)), Disjoint s t ∧ s.card ≤ d+1 ∧ t.card ≤ d+1 ∧
        (f '' face s ∩ f '' face t).Nonempty) ∧
    ∀ (p : Fin 5 → Fin 2 → ℝ) (γ : Fin 5 → Fin 5 → ℝ → Fin 2 → ℝ),
      (∀ i j, i < j → ContinuousOn (γ i j) (Icc 0 1)) →
      (∀ i j, i < j → γ i j 0 = p i) → (∀ i j, i < j → γ i j 1 = p j) →
      ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        (γ i j '' Icc 0 1 ∩ γ k l '' Icc 0 1).Nonempty :=
  ⟨fun _ hd f cf => vanKampenFlores hd f cf, fivePoints⟩

end Arche.Lessons.TopologicalCombinatorics.VanKampenFlores
