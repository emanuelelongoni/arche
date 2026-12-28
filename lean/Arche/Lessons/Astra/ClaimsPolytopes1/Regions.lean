import Mathlib

/-! Count regions by inserting one hyperplane. An old strict sign cell
splits precisely when it meets the new hyperplane. -/

namespace Arche.Lessons.Astra.ClaimsPolytopes1.Regions
open Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [DecidableEq ι]
variable (h : ι → E →ᴬ[ℝ] ℝ)

def flat (S : Set E) := ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, (1-t) • x + t • y ∈ S

def wall (i : ι) := {x | h i x = 0}

def cell (A b : Finset ι) :=
  {x : E | ∀ i ∈ A, if i ∈ b then 0 < h i x else h i x < 0}

def cells (A : Finset ι) (S : Set E) : Finset (Finset ι) := by
  classical
  exact A.powerset.filter (fun b => (S ∩ cell h A b).Nonempty)

variable {h} {A b : Finset ι} {S : Set E} {i : ι}

lemma mem_cells : b ∈ cells h A S ↔ b ⊆ A ∧ (S ∩ cell h A b).Nonempty := by
  simp [cells]

lemma affine (g : E →ᴬ[ℝ] ℝ) (x y : E) (t : ℝ) :
    g ((1-t) • x + t • y) = (1-t) * g x + t * g y := by
  have e := g.toAffineMap.apply_lineMap x y t
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_ring] at e
  exact e

omit [DecidableEq ι] in
lemma flat_wall (h : ι → E →ᴬ[ℝ] ℝ) (i : ι) : flat (wall h i) := by
  intro x hx y hy t
  change h i x = 0 at hx
  change h i y = 0 at hy
  change h i _ = 0
  rw [affine,hx,hy]
  ring

lemma flat_inter {U : Set E} (hs : flat S) (hu : flat U) : flat (S ∩ U) :=
  fun x hx y hy t => ⟨hs x hx.1 y hy.1 t,hu x hx.2 y hy.2 t⟩

lemma flat_convex (hs : flat S) : Convex ℝ S := by
  intro x hx y hy a b _ _ eq
  rw [show a = 1-b by linarith]
  exact hs x hx y hy b

lemma cell_open (h : ι → E →ᴬ[ℝ] ℝ) (A b : Finset ι) : IsOpen (cell h A b) := by
  have e : cell h A b = ⋂ i ∈ A, {x | if i ∈ b then 0 < h i x else h i x < 0} := by
    ext x
    simp [cell]
  rw [e]
  apply isOpen_biInter_finset
  intro i _
  by_cases hi : i ∈ b
  · simp only [ite_eq_left hi]
    exact isOpen_lt continuous_const (h i).continuous
  · simp only [ite_eq_right hi]
    exact isOpen_lt (h i).continuous continuous_const

lemma cell_convex (h : ι → E →ᴬ[ℝ] ℝ) (A b : Finset ι) : Convex ℝ (cell h A b) := by
  intro x hx y hy u v hu hv eq i hi
  specialize hx i hi
  specialize hy i hi
  have e : h i (u • x + v • y) = u * h i x + v * h i y := by
    rw [show u = 1-v by linarith,affine]
  rw [e]
  have p : 0 < u ∨ 0 < v := by by_contra! H; linarith [H.1,H.2]
  split_ifs at hx hy ⊢
  · rcases p with p|p
    · exact add_pos_of_pos_of_nonneg (mul_pos p hx) (mul_nonneg hv hy.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos p hy)
  · rcases p with p|p
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg p hx) (mul_nonpos_of_nonneg_of_nonpos hv hy.le)
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu hx.le) (mul_neg_of_pos_of_neg p hy)

lemma both (hs : flat S) (off : ∃ y ∈ S, h i y ≠ 0)
    (meet : (S ∩ wall h i ∩ cell h A b).Nonempty) :
    (S ∩ {x | h i x < 0} ∩ cell h A b).Nonempty ∧
    (S ∩ {x | 0 < h i x} ∩ cell h A b).Nonempty := by
  obtain ⟨x,⟨hx,zero⟩,cx⟩ := meet
  obtain ⟨y,hy,ne⟩ := off
  change h i x = 0 at zero
  let p (t : ℝ) := (1-t) • x + t • y
  have cp : Continuous p := by unfold p; fun_prop
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ cell h A b :=
    (cp.tendsto 0).eventually ((cell_open h A b).eventually_mem (by simpa [p]))
  obtain ⟨t,⟨ct,ct'⟩,ht⟩ := ((ev.and ((continuous_neg.tendsto' 0 0 (by simp)).eventually ev)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  have e (s) : h i (p s) = s * h i y := by simp only [p,affine,zero,mul_zero,zero_add]
  rcases ne.lt_or_gt with l|l
  · exact ⟨⟨p t,⟨hs x hx y hy t,by simp only [mem_ofPred_eq,e]; exact mul_neg_of_pos_of_neg ht l⟩,ct⟩,
      ⟨p (-t),⟨hs x hx y hy (-t),by simp only [mem_ofPred_eq,e]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) l⟩,ct'⟩⟩
  · exact ⟨⟨p (-t),⟨hs x hx y hy (-t),by simp only [mem_ofPred_eq,e]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) l⟩,ct'⟩,
      ⟨p t,⟨hs x hx y hy t,by simp only [mem_ofPred_eq,e]; exact mul_pos ht l⟩,ct⟩⟩

lemma insert_count (hs : flat S) (hi : i ∉ A) (off : ∃ y ∈ S, h i y ≠ 0) :
    (cells h (insert i A) S).card =
    (cells h A S).card + (cells h A (S ∩ wall h i)).card := by
  let L := cells h A (S ∩ {x | h i x < 0})
  let R := cells h A (S ∩ {x | 0 < h i x})
  have un : L ∪ R = cells h A S := by
    ext b
    simp only [L,R,Finset.mem_union,mem_cells]
    constructor
    · rintro (⟨sub,x,⟨hx,_⟩,cx⟩ | ⟨sub,x,⟨hx,_⟩,cx⟩) <;> exact ⟨sub,x,hx,cx⟩
    rintro ⟨sub,x,hx,cx⟩
    rcases lt_trichotomy (h i x) 0 with l|l|l
    · exact Or.inl ⟨sub,x,⟨hx,l⟩,cx⟩
    · exact Or.inl ⟨sub,(both hs off ⟨x,⟨hx,l⟩,cx⟩).1⟩
    exact Or.inr ⟨sub,x,⟨hx,l⟩,cx⟩
  have inter : L ∩ R = cells h A (S ∩ wall h i) := by
    ext b
    simp only [L,R,Finset.mem_inter,mem_cells]
    constructor
    · rintro ⟨⟨sub,x,⟨hx,nx⟩,cx⟩,_,y,⟨hy,py⟩,cy⟩
      obtain ⟨z,⟨sz,cz⟩,hz⟩ :=
        ((flat_convex hs).inter (cell_convex h A b)).isPreconnected.intermediate_value
          (a := x) (b := y) ⟨hx,cx⟩ ⟨hy,cy⟩ (h i).continuous.continuousOn
          (show 0 ∈ Icc (h i x) (h i y) from ⟨nx.le,py.le⟩)
      exact ⟨sub,z,⟨sz,hz⟩,cz⟩
    rintro ⟨sub,m⟩
    exact ⟨⟨sub,(both hs off m).1⟩,sub,(both hs off m).2⟩
  let f (b : Finset ι) := insert i b
  have eq : cells h (insert i A) S = L ∪ R.image f := by
    ext b
    simp only [L,R,Finset.mem_union,Finset.mem_image,mem_cells]
    constructor
    · rintro ⟨sub,x,hx,cx⟩
      have p := cx i (Finset.mem_insert_self ..)
      by_cases ib : i ∈ b
      · right
        refine ⟨b.erase i,⟨?_,x,⟨hx,by simpa [ib] using p⟩,?_⟩,Finset.insert_erase ib⟩
        · intro j hj
          obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (sub hj)).resolve_left ne
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simpa [ne] using cx j (Finset.mem_insert_of_mem hj)
      left
      refine ⟨?_,x,⟨hx,by simpa [ib] using p⟩,fun j hj => cx j (Finset.mem_insert_of_mem hj)⟩
      intro j hj
      exact (Finset.mem_insert.mp (sub hj)).resolve_left (by rintro rfl; contradiction)
    rintro (⟨sub,x,⟨hx,nx⟩,cx⟩ | ⟨d,⟨sub,x,⟨hx,px⟩,cx⟩,rfl⟩)
    · refine ⟨sub.trans (Finset.subset_insert ..),x,hx,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [ite_eq_right (fun h => hi (sub h))]
        exact nx
      exact cx j hj
    refine ⟨Finset.insert_subset_insert i sub,x,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa [f] using px
    have ne : j ≠ i := by rintro rfl; contradiction
    simpa [f,ne] using cx j hj
  have dis : Disjoint L (R.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hr
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hr
    exact hi ((mem_cells.mp hb).1 (Finset.mem_insert_self ..))
  have inj : Set.InjOn f ↑R := by
    have er : ∀ b ∈ R, (f b).erase i = b :=
      fun b hb => Finset.erase_insert (fun m => hi ((mem_cells.mp hb).1 m))
    intro b hb d hd e
    rw [← er b hb,e,er d hd]
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj,
    ← Finset.card_union_add_card_inter,un,inter]

lemma positive {x : E} (hx : ∀ i ∈ A, h i x ≠ 0) :
    x ∈ cell h A (A.filter fun i => 0 < h i x) := by
  intro i hi
  simp only [Finset.mem_filter,hi,true_and]
  split
  · assumption
  exact lt_of_le_of_ne (le_of_not_gt ‹_›) (hx i hi)

lemma signs {x : E} (sub : b ⊆ A) (hx : x ∈ cell h A b) :
    b = A.filter fun i => 0 < h i x := by
  ext i
  rw [Finset.mem_filter]
  constructor
  · intro hi
    exact ⟨sub hi, by simpa [hi] using hx i (sub hi)⟩
  rintro ⟨hi,p⟩
  by_contra ne
  exact p.not_gt (by simpa [ne] using hx i hi)

lemma empty_count (h : ι → E →ᴬ[ℝ] ℝ) (ne : S.Nonempty) :
    (cells h ∅ S).card = 1 := by
  have e : cells h ∅ S = {∅} := by
    ext b
    simp [mem_cells,cell,ne]
  rw [e,Finset.card_singleton]

lemma point_count {x : E} (hx : ∀ i ∈ A, h i x ≠ 0) :
    (cells h A {x}).card = 1 := by
  have e : cells h A {x} = {A.filter fun i => 0 < h i x} := by
    ext b
    rw [mem_cells,Finset.mem_singleton]
    constructor
    · rintro ⟨sub,y,(rfl : y = x),cy⟩
      exact signs sub cy
    rintro rfl
    exact ⟨Finset.filter_subset _ _,x,rfl,positive hx⟩
  rw [e,Finset.card_singleton]

lemma one (A : Finset ι) (hs : flat S) (many : S.Nontrivial)
    (unique : ∀ i ∈ A, ∃! x, x ∈ S ∧ h i x = 0)
    (no2 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ x ∈ S, h i x = 0 → h j x ≠ 0) :
    (cells h A S).card = A.card + 1 := by
  induction A using Finset.induction_on with
  | empty => exact empty_count h many.nonempty
  | @insert i A hi ih =>
    have sub := Finset.subset_insert i A
    have ii := Finset.mem_insert_self i A
    obtain ⟨x,⟨hx,z⟩,un⟩ := unique i ii
    obtain ⟨y,hy,ne⟩ := many.exists_ne x
    have off : ∃ y ∈ S, h i y ≠ 0 := ⟨y,hy,fun e => ne (un y ⟨hy,e⟩)⟩
    have eq : S ∩ wall h i = {x} := by
      ext y
      exact ⟨fun hy => un y hy,fun hy => by rw [mem_singleton_iff.mp hy]; exact ⟨hx,z⟩⟩
    have p : ∀ j ∈ A, h j x ≠ 0 :=
      fun j hj => no2 i ii j (sub hj) (by rintro rfl; contradiction) x hx z
    rw [insert_count hs hi off,eq,point_count p,Finset.card_insert_of_notMem hi,
      ih (fun j hj => unique j (sub hj)) (fun j hj k hk => no2 j (sub hj) k (sub hk))]

lemma two (A : Finset ι) (hs : flat S) (ne : S.Nonempty)
    (proper : ∀ i ∈ A, ∃ x ∈ S, h i x ≠ 0)
    (lines : ∀ i ∈ A, (S ∩ wall h i).Nontrivial)
    (pairs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃! x, x ∈ S ∧ h i x = 0 ∧ h j x = 0)
    (no3 : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ∀ x ∈ S, h i x = 0 → h j x = 0 → h k x ≠ 0) :
    (cells h A S).card = A.card.choose 2 + A.card + 1 := by
  induction A using Finset.induction_on with
  | empty => simpa using empty_count h ne
  | @insert i A hi ih =>
    have sub := Finset.subset_insert i A
    have ii := Finset.mem_insert_self i A
    have diff : ∀ j ∈ A, i ≠ j := by rintro j hj rfl; contradiction
    have e := ih (fun j hj => proper j (sub hj)) (fun j hj => lines j (sub hj))
      (fun j hj k hk => pairs j (sub hj) k (sub hk))
      (fun j hj k hk l hl => no3 j (sub hj) k (sub hk) l (sub hl))
    have p : ∀ j ∈ A, ∃! x, x ∈ S ∩ wall h i ∧ h j x = 0 := by
      intro j hj
      simpa only [wall,mem_inter_iff,mem_ofPred_eq,and_assoc] using
        pairs i ii j (sub hj) (diff j hj)
    have r := one A (flat_inter hs (flat_wall h i)) (lines i ii) p
      (fun j hj k hk jk x hx => no3 i ii j (sub hj) k (sub hk)
        (diff j hj) (diff k hk) jk x hx.1 hx.2)
    rw [insert_count hs hi (proper i ii),e,r,Finset.card_insert_of_notMem hi,
      Nat.choose_succ_succ A.card 1,Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 from rfl]
    omega

lemma three (A : Finset ι)
    (proper : ∀ i ∈ A, ∃ x, h i x ≠ 0)
    (planes : ∀ i ∈ A, (wall h i).Nonempty)
    (cut : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ x ∈ wall h i, h j x ≠ 0)
    (lines : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (wall h i ∩ wall h j).Nontrivial)
    (triple : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ∃! x, h i x = 0 ∧ h j x = 0 ∧ h k x = 0)
    (no4 : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ l ∈ A, i ≠ j → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l → k ≠ l → ∀ x, h i x = 0 → h j x = 0 → h k x = 0 → h l x ≠ 0) :
    (cells h A univ).card = A.card.choose 3 + A.card.choose 2 + A.card + 1 := by
  induction A using Finset.induction_on with
  | empty => simpa using empty_count h univ_nonempty
  | @insert i A hi ih =>
    have sub := Finset.subset_insert i A
    have ii := Finset.mem_insert_self i A
    have diff : ∀ j ∈ A, i ≠ j := by rintro j hj rfl; contradiction
    have e := ih (fun j hj => proper j (sub hj)) (fun j hj => planes j (sub hj))
      (fun j hj k hk => cut j (sub hj) k (sub hk))
      (fun j hj k hk => lines j (sub hj) k (sub hk))
      (fun j hj k hk l hl => triple j (sub hj) k (sub hk) l (sub hl))
      (fun j hj k hk l hl m hm => no4 j (sub hj) k (sub hk) l (sub hl) m (sub hm))
    have r := two A (flat_wall h i) (planes i ii)
      (fun j hj => cut i ii j (sub hj) (diff j hj))
      (fun j hj => lines i ii j (sub hj) (diff j hj))
      (fun j hj k hk => triple i ii j (sub hj) k (sub hk) (diff j hj) (diff k hk))
      (fun j hj k hk l hl => no4 i ii j (sub hj) k (sub hk) l (sub hl)
        (diff j hj) (diff k hk) (diff l hl))
    obtain ⟨x,hx⟩ := proper i ii
    have hs : flat (univ : Set E) := by intro _ _ _ _ _; trivial
    rw [insert_count hs hi (h := h) ⟨x,mem_univ x,hx⟩,univ_inter,e,r,
      Finset.card_insert_of_notMem hi,Nat.choose_succ_succ A.card 2,
      Nat.choose_succ_succ A.card 1,Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 from rfl,show Nat.succ 2 = 3 from rfl]
    omega

def outside (h : ι → E →ᴬ[ℝ] ℝ) (A : Finset ι) := {x | ∀ i ∈ A, h i x ≠ 0}

def components (h : ι → E →ᴬ[ℝ] ℝ) (A : Finset ι) :=
  connectedComponentIn (outside h A) '' outside h A

lemma cell_outside : cell h A b ⊆ outside h A := by
  intro y hy i hi
  specialize hy i hi
  split at hy
  · exact hy.ne'
  exact hy.ne

lemma component {x : E} (hx : x ∈ cell h A b) :
    connectedComponentIn (outside h A) x = cell h A b := by
  refine Subset.antisymm ?_ ((cell_convex h A b).isPreconnected.subset_connectedComponentIn
    hx cell_outside)
  intro y hy i hi
  have mx := mem_connectedComponentIn (cell_outside hx)
  have no : ∀ {u v}, u ∈ connectedComponentIn (outside h A) x →
      v ∈ connectedComponentIn (outside h A) x → h i u ≤ 0 → 0 ≤ h i v → False := by
    intro u v hu hv lu lv
    obtain ⟨z,hz,z0⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hu hv (h i).continuous.continuousOn (show 0 ∈ Icc (h i u) (h i v) from ⟨lu,lv⟩)
    exact connectedComponentIn_subset (outside h A) x hz i hi z0
  specialize hx i hi
  split_ifs at hx ⊢
  · exact lt_of_not_ge (fun e => no hy mx e hx.le)
  exact lt_of_not_ge (fun e => no mx hy hx.le e)

lemma region_count (h : ι → E →ᴬ[ℝ] ℝ) (A : Finset ι) :
    (components h A).ncard = (cells h A univ).card := by
  classical
  have e : components h A = cell h A '' ↑(cells h A univ) := by
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      have cx := positive (show ∀ i ∈ A, h i x ≠ 0 from hx)
      exact ⟨_,mem_cells.mpr ⟨Finset.filter_subset _ _,x,mem_univ x,cx⟩,(component cx).symm⟩
    rintro ⟨b,hb,rfl⟩
    obtain ⟨_,x,_,cx⟩ := mem_cells.mp hb
    exact ⟨x,cell_outside cx,component cx⟩
  have inj : InjOn (cell h A) ↑(cells h A univ) := by
    intro b hb d hd eq
    obtain ⟨sb,x,_,cx⟩ := mem_cells.mp hb
    exact (signs sb cx).trans (signs (mem_cells.mp hd).1 (eq ▸ cx : x ∈ cell h A d)).symm
  rw [e,← Finset.coe_image,Set.ncard_coe_finset,Finset.card_image_of_injOn inj]

/-- Lines in a plane, each a proper affine zero set with two distinct points. -/
theorem line_regions (h : ι → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ) (A : Finset ι)
    (proper : ∀ i ∈ A, ∃ x, h i x ≠ 0)
    (lines : ∀ i ∈ A, (wall h i).Nontrivial)
    (pairs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃! x, h i x = 0 ∧ h j x = 0)
    (no3 : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ∀ x, h i x = 0 → h j x = 0 → h k x ≠ 0) :
    (components h A).ncard = A.card.choose 2 + A.card + 1 := by
  rw [region_count]
  apply two A (by intro _ _ _ _ _; trivial) univ_nonempty
  · simpa using proper
  · simpa using lines
  · simpa using pairs
  simpa using no3

/-- Planes in space. Each pair cuts a proper subset of either plane
containing at least two distinct points. -/
theorem plane_regions (h : ι → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (A : Finset ι)
    (proper : ∀ i ∈ A, ∃ x, h i x ≠ 0)
    (planes : ∀ i ∈ A, (wall h i).Nonempty)
    (cut : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ x ∈ wall h i, h j x ≠ 0)
    (lines : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (wall h i ∩ wall h j).Nontrivial)
    (triple : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ∃! x, h i x = 0 ∧ h j x = 0 ∧ h k x = 0)
    (no4 : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ l ∈ A, i ≠ j → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l → k ≠ l → ∀ x, h i x = 0 → h j x = 0 → h k x = 0 → h l x ≠ 0) :
    (components h A).ncard = A.card.choose 3 + A.card.choose 2 + A.card + 1 := by
  rw [region_count]
  exact three A proper planes cut lines triple no4

theorem regions :
    (∀ (h : ι → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ) (A : Finset ι)
    (_proper : ∀ i ∈ A, ∃ x, h i x ≠ 0)
    (_lines : ∀ i ∈ A, (wall h i).Nontrivial)
    (_pairs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃! x, h i x = 0 ∧ h j x = 0)
    (_no3 : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ∀ x, h i x = 0 → h j x = 0 → h k x ≠ 0),
    (components h A).ncard = A.card.choose 2 + A.card + 1) ∧
    (∀ (h : ι → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (A : Finset ι)
    (_proper : ∀ i ∈ A, ∃ x, h i x ≠ 0)
    (_planes : ∀ i ∈ A, (wall h i).Nonempty)
    (_cut : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ x ∈ wall h i, h j x ≠ 0)
    (_lines : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (wall h i ∩ wall h j).Nontrivial)
    (_triple : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ∃! x, h i x = 0 ∧ h j x = 0 ∧ h k x = 0)
    (_no4 : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ l ∈ A, i ≠ j → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l → k ≠ l → ∀ x, h i x = 0 → h j x = 0 → h k x = 0 → h l x ≠ 0),
    (components h A).ncard = A.card.choose 3 + A.card.choose 2 + A.card + 1) :=
  ⟨line_regions,plane_regions⟩

end
end Arche.Lessons.Astra.ClaimsPolytopes1.Regions
