import Mathlib
import Arche.Lessons.Convex.Hull
import Arche.Lessons.Convex.Separation

open Finset Module Filter Topology Metric
open scoped RealInnerProductSpace
namespace Arche.Lessons.Convex.Helly

variable {ι : Type*}

def Meet {E : Type*} (C : ι → Set E) (s : Finset ι) := ∃ x, ∀ i ∈ s, x ∈ C i

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def FiniteClaim (C : ι → Set E) := ∀ s : Finset ι,
  finrank ℝ E + 1 ≤ s.card → (∀ i ∈ s, Convex ℝ (C i)) →
  (∀ t ⊆ s, t.card = finrank ℝ E + 1 → Meet C t) → Meet C s

/-- geo.convex.helly.proof-by-radon (a) -/
theorem byRadon (C : ι → Set E) : FiniteClaim C := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro d cv test
    rcases d.eq_or_lt with h | h
    · exact test s (Subset.refl _) h.symm
    have omitOne (i : s) : Meet C (s.erase i.val) := by
      apply ih _ (erase_ssubset i.property)
      · rw [card_erase_of_mem i.property]; omega
      · exact fun j hj => cv j (mem_of_mem_erase hj)
      exact fun t ht => test t (ht.trans (erase_subset _ _))
    unfold Meet at omitOne
    choose x hx using omitOne
    obtain ⟨t,ts,dt⟩ := exists_subset_card_eq (show finrank ℝ E + 2 ≤ s.card by omega)
    let a (i : t) := x ⟨i.val,ts i.property⟩
    obtain ⟨I,z,hz,hz'⟩ := Hull.radon a (by rw [Fintype.card_coe,dt])
    refine ⟨z,fun m hm => ?_⟩
    have side (J : Set t) (hJ : ∀ i ∈ J, m ≠ i.val) :
        convexHull ℝ (a '' J) ⊆ C m := by
      apply convexHull_min _ (cv m hm)
      rintro _ ⟨i,hi,rfl⟩
      exact hx ⟨i.val,ts i.property⟩ m (mem_erase.mpr ⟨hJ i hi,hm⟩)
    by_cases b : ∀ i ∈ I, m ≠ i.val
    · exact side I b hz
    push Not at b
    obtain ⟨i,hi,e⟩ := b
    exact side Iᶜ (fun j hj f => hj ((Subtype.ext (e.symm.trans f) : i = j) ▸ hi)) hz'
end Algebra

/-- geo.convex.false-helly-infinite.witness -/
theorem rays :
    (∀ k : ℕ, IsClosed (Set.Ici (k+1 : ℝ)) ∧ Convex ℝ (Set.Ici (k+1 : ℝ))) ∧
    (∀ s : Finset ℕ, Meet (fun k : ℕ => Set.Ici (k+1 : ℝ)) s) ∧
    ¬ ∃ x : ℝ, ∀ k : ℕ, x ∈ Set.Ici (k+1 : ℝ) := by
  refine ⟨fun _ => ⟨isClosed_Ici,convex_Ici _⟩,fun s => ⟨(s.sup id : ℕ) + (1:ℝ),?_⟩,?_⟩
  · intro i hi
    change (i:ℝ) + 1 ≤ (↑(s.sup id):ℝ) + 1
    have h : i ≤ s.sup id := le_sup (f := id) hi
    exact_mod_cast Nat.add_le_add_right h 1
  rintro ⟨x,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  linarith [Set.mem_Ici.mp (h n)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def CompactClaim (C : ι → Set E) := (∃ s : Finset ι, finrank ℝ E + 1 ≤ s.card) →
  (∀ i, IsCompact (C i)) → (∀ i, Convex ℝ (C i)) →
  (∀ t : Finset ι, t.card = finrank ℝ E + 1 → Meet C t) → ∃ x, ∀ i, x ∈ C i

omit [FiniteDimensional ℝ E] in
lemma compactBase (C : ι → Set E) (fin : FiniteClaim C)
    (s : Finset ι) (hs : finrank ℝ E + 1 ≤ s.card) (j : ι) (K : IsCompact (C j))
    (cl : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (test : ∀ t : Finset ι, t.card = finrank ℝ E + 1 → Meet C t) :
    ∃ x, ∀ i, x ∈ C i := by
  classical
  suffices (C j ∩ ⋂ i, C i).Nonempty from by
    obtain ⟨x,_,h⟩ := this
    exact ⟨x,Set.mem_iInter.mp h⟩
  apply K.inter_iInter_nonempty C cl
  intro t
  obtain ⟨x,hx⟩ := fin (insert j (s ∪ t)) (hs.trans (card_le_card (subset_union_left.trans (subset_insert _ _))))
    (fun i _ => cv i) (fun u _ => test u)
  exact ⟨x,hx j (mem_insert_self _ _),Set.mem_iInter₂.mpr fun i hi => hx i (mem_insert_of_mem (mem_union_right _ hi))⟩

/-- geo.convex.false-helly-infinite.witness. One compact member suffices. -/
theorem oneCompact (C : ι → Set E) (s : Finset ι) (hs : finrank ℝ E + 1 ≤ s.card)
    (j : ι) (K : IsCompact (C j)) (cl : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (test : ∀ t : Finset ι, t.card = finrank ℝ E + 1 → Meet C t) :
    ∃ x, ∀ i, x ∈ C i := compactBase C (byRadon C) s hs j K cl cv test

omit [FiniteDimensional ℝ E] in
lemma compactStep (C : ι → Set E) (fin : FiniteClaim C) : CompactClaim C := by
  rintro ⟨s,hs⟩ K cv test
  obtain ⟨j,_⟩ := card_pos.mp (show 0 < s.card by omega)
  exact compactBase C fin s hs j (K j) (fun i => (K i).isClosed) cv test

/-- geo.convex.helly.proof-by-radon (b) -/
theorem compactRadon (C : ι → Set E) : CompactClaim C := compactStep C (byRadon C)


/-- x.geo.convex.transversal.solution. Lines are vertical or given by slope and intercept. -/
theorem transversal (s : Finset ι) (d : 3 ≤ s.card) (x a b : ι → ℝ)
    (inj : Set.InjOn x s)
    (h : ∀ t ⊆ s, t.card = 3 →
      (∃ v, ∀ i ∈ t, x i = v ∧ a i ≤ b i) ∨
      ∃ m c : ℝ, ∀ i ∈ t, a i ≤ m*x i+c ∧ m*x i+c ≤ b i) :
    ∃ m c : ℝ, ∀ i ∈ s, a i ≤ m*x i+c ∧ m*x i+c ≤ b i := by
  let C (i : ι) := {p : ℝ × ℝ | a i ≤ p.1*x i+p.2 ∧ p.1*x i+p.2 ≤ b i}
  have cv (i : ι) : Convex ℝ (C i) := by
    rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ r t hr ht e
    simp only [C,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hp hr,mul_le_mul_of_nonneg_left hq ht,
        congrArg (· * a i) e]
    · linarith [mul_le_mul_of_nonneg_left hp' hr,mul_le_mul_of_nonneg_left hq' ht,
        congrArg (· * b i) e]
  have dim : finrank ℝ (ℝ × ℝ) + 1 = 3 := by simp [finrank_prod]
  suffices Meet C s from by obtain ⟨p,hp⟩ := this; exact ⟨p.1,p.2,hp⟩
  apply byRadon C s (by omega) (fun i _ => cv i)
  intro t ht dt
  rw [dim] at dt
  rcases h t ht dt with ⟨v,hv⟩ | ⟨m,c,hmc⟩
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < t.card by omega)
    exact (ne (inj (ht hi) (ht hj) ((hv i hi).1.trans (hv j hj).1.symm))).elim
  exact ⟨(m,c),hmc⟩

omit [FiniteDimensional ℝ E] in
lemma closer {p x u : E} (h : 0 < ⟪u,p-x⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (x+t • u) p < dist x p := by
  have lim : Tendsto (fun t : ℝ => t * ‖u‖^2) (𝓝[>] 0) (𝓝 (0 * ‖u‖^2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds
    (show 0 * ‖u‖^2 < 2 * ⟪u,p-x⟫ by linarith))] with t ht ht'
  change 0 < t at ht
  change t * ‖u‖^2 < 2 * ⟪u,p-x⟫ at ht'
  rw [dist_comm,dist_comm x,dist_eq_norm,dist_eq_norm,← sub_sub]
  have sq := norm_sub_sq_real (p-x) (t • u)
  rw [real_inner_smul_right, real_inner_comm, norm_smul,Real.norm_of_nonneg ht.le] at sq
  nlinarith [mul_lt_mul_of_pos_left ht' ht, norm_nonneg (p-x)]

lemma minimize (C : ι → Set E) (s : Finset ι) (ne : s.Nonempty)
    (K : ∀ i ∈ s, IsCompact (C i)) (N : ∀ i ∈ s, (C i).Nonempty) :
    ∃ x : E, ∀ y : E, s.sup' ne (fun i => infDist x (C i)) ≤
      s.sup' ne (fun i => infDist y (C i)) := by
  let D (x : E) := s.sup' ne (fun i => infDist x (C i))
  have cont : Continuous D := by
    have e : D = s.sup' ne (fun i x => infDist x (C i)) := by
      funext x
      rw [Finset.sup'_apply]
    rw [e]
    exact
      (Continuous.finset_sup' (f := fun i x => infDist x (C i)) ne
        (fun i _ => continuous_infDist_pt _))
  apply cont.exists_forall_le_of_isBounded 0
  obtain ⟨j,hj⟩ := ne
  apply ((K j hj).isBounded.cthickening (δ := D 0)).subset
  intro x hx
  obtain ⟨p,hp,he⟩ := (K j hj).isClosed.exists_infDist_eq_dist (N j hj) x
  exact mem_cthickening_of_dist_le x p _ _ hp (he ▸
    (le_sup' (fun i => infDist x (C i)) hj).trans (show D x ≤ D 0 from hx))


lemma activeHull (C : ι → Set E) (s : Finset ι) (ne : s.Nonempty)
    (x : E) (p : ι → E) (hp : ∀ i ∈ s, p i ∈ C i ∧ infDist x (C i) = dist x (p i))
    (d : ℝ) (low : ∀ y, d ≤ s.sup' ne (fun i => infDist y (C i)))
    (high : ∀ i ∈ s, infDist x (C i) ≤ d) (act : ∃ i ∈ s, infDist x (C i) = d) :
    x ∈ convexHull ℝ (p '' {i | i ∈ s ∧ infDist x (C i) = d}) := by
  classical
  let A := {i | i ∈ s ∧ infDist x (C i) = d}
  have fin : A.Finite := s.finite_toSet.subset fun _ h => h.1
  obtain ⟨j,hj,ej⟩ := act
  have hn : (convexHull ℝ (p '' A)).Nonempty :=
    ⟨p j,subset_convexHull ℝ _ ⟨j,⟨hj,ej⟩,rfl⟩⟩
  by_contra outside
  obtain ⟨v,_,c,sep⟩ := Separation.strictSep ((fin.image p).isCompact_convexHull ℝ).isClosed
    hn (convex_convexHull ℝ _) outside
  have improve (i) (hi : i ∈ s) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, infDist (x+t • (-v)) (C i) < d := by
    rcases (high i hi).eq_or_lt with e | lt
    · obtain ⟨l,r⟩ := sep (p i) (subset_convexHull ℝ _ ⟨i,⟨hi,e⟩,rfl⟩)
      have dir : 0 < ⟪-v,p i-x⟫ := by rw [inner_neg_left,inner_sub_right]; linarith
      filter_upwards [closer dir] with t ht
      exact lt_of_le_of_lt (infDist_le_dist_of_mem (hp i hi).1)
        (ht.trans_eq ((hp i hi).2.symm.trans e))
    have cont : Continuous (fun t : ℝ => infDist (x+t • (-v)) (C i)) :=
      (continuous_infDist_pt _).comp (by fun_prop)
    exact (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using lt))
  obtain ⟨t,ht⟩ := ((eventually_all_finset s).mpr improve).exists
  exact (low _).not_gt ((sup'_lt_iff ne).mpr ht)


lemma compactFinite (C : ι → Set E) (s : Finset ι) (ne : s.Nonempty)
    (K : ∀ i ∈ s, IsCompact (C i)) (N : ∀ i ∈ s, (C i).Nonempty)
    (cv : ∀ i ∈ s, Convex ℝ (C i))
    (test : ∀ t ⊆ s, t.card ≤ finrank ℝ E + 1 → Meet C t) : Meet C s := by
  classical
  obtain ⟨x,low⟩ := minimize C s ne K N
  let d := s.sup' ne (fun i => infDist x (C i))
  have high (i) (hi : i ∈ s) : infDist x (C i) ≤ d := le_sup' (fun k => infDist x (C k)) hi
  choose! p hp he using fun i hi => (K i hi).isClosed.exists_infDist_eq_dist (N i hi) x
  by_cases pos : 0 < d
  case neg =>
    refine ⟨x,fun i hi => ?_⟩
    have e := dist_le_zero.mp ((he i hi).symm.le.trans ((high i hi).trans (not_lt.mp pos)))
    exact e.symm ▸ hp i hi
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_sup' ne (fun i => infDist x (C i))
  have hull := activeHull C s ne x p (fun i hi => ⟨hp i hi,he i hi⟩) d low high ⟨j,hj,ej.symm⟩
  obtain ⟨α,f,z,I,w,card,hz,hw,one,avg⟩ := Hull.small hull
  let _ : Nonempty ι := ⟨j⟩
  choose! g hg eq using hz
  obtain ⟨y,hy⟩ := test (I.image g) (by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (hg k hk).1) (card_image_le.trans card)
  have bound (k) (hk : k ∈ I) : d^2 ≤ ⟪y-x,z k-x⟫ := by
    obtain ⟨hi,hd⟩ := hg k hk
    rw [← eq k hk]
    have best : Separation.Best (C (g k)) x (p (g k)) := by
      intro q hq
      rw [← dist_eq_norm,← dist_eq_norm,← he _ hi]
      exact infDist_le_dist_of_mem hq
    have angle := Separation.angle (cv _ hi) (hp _ hi) best y (hy _ (mem_image_of_mem g hk))
    have len : ‖p (g k)-x‖ = d := by rw [← dist_eq_norm,dist_comm,← he _ hi,hd]
    have a : 0 ≤ ⟪y-p (g k),p (g k)-x⟫ := by
      rw [real_inner_comm,← neg_sub x,inner_neg_left]
      exact neg_nonneg.mpr angle
    rw [show y-x = (y-p (g k))+(p (g k)-x) by abel,inner_add_left,
      real_inner_self_eq_norm_sq,len]
    linarith
  have total := sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (bound k hk) (hw k hk))
  simp only [← sum_mul,one,one_mul,← real_inner_smul_right,← inner_sum,smul_sub,
    sum_sub_distrib,avg,← sum_smul,one_smul,sub_self,inner_zero_right] at total
  exact False.elim ((sq_pos_of_pos pos).not_ge total)

/-- geo.convex.helly.proof-by-a-smallest-distance (a) -/
theorem byDistance (C : ι → Set E) : FiniteClaim C := by
  classical
  intro s d cv test
  let T := s.powersetCard (finrank ℝ E + 1)
  have points (t) (ht : t ∈ T) := test t (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2
  unfold Meet at points
  choose! z hz using points
  let P := z '' (T : Set (Finset ι))
  let B (i : ι) := convexHull ℝ (P ∩ C i)
  have sub (i) (hi : i ∈ s) : B i ⊆ C i := convexHull_min Set.inter_subset_right (cv i hi)
  have common (t : Finset ι) (ht : t ⊆ s) (dt : t.card ≤ finrank ℝ E + 1) : Meet B t := by
    obtain ⟨u,tu,us,du⟩ := exists_subsuperset_card_eq ht dt d
    have hu : u ∈ T := mem_powersetCard.mpr ⟨us,du⟩
    exact ⟨z u,fun i hi => subset_convexHull ℝ _ ⟨⟨u,hu,rfl⟩,hz u hu i (tu hi)⟩⟩
  have N (i) (hi : i ∈ s) : (B i).Nonempty := by
    obtain ⟨x,hx⟩ := common {i} (singleton_subset_iff.mpr hi) (by simp)
    exact ⟨x,hx i (mem_singleton_self _)⟩
  obtain ⟨x,hx⟩ := compactFinite B s (card_pos.mp (by omega))
    (fun i _ => (((T.finite_toSet.image z).inter_of_left (C i))).isCompact_convexHull ℝ)
    N (fun _ _ => convex_convexHull ℝ _) common
  exact ⟨x,fun i hi => sub i hi (hx i hi)⟩

/-- geo.convex.helly.proof-by-a-smallest-distance (b) -/
theorem compactDistance (C : ι → Set E) : CompactClaim C := compactStep C (byDistance C)

/-- geo.convex.helly.proof-by-radon -/
theorem hellyRadon (C : ι → Set E) : FiniteClaim C ∧ CompactClaim C :=
  ⟨byRadon C,compactRadon C⟩

/-- geo.convex.helly.proof-by-a-smallest-distance -/
theorem hellyDistance (C : ι → Set E) : FiniteClaim C ∧ CompactClaim C :=
  ⟨byDistance C,compactDistance C⟩

end Arche.Lessons.Convex.Helly
