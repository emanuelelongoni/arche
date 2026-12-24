import Arche.Lessons.RiemannIntegral.Rules
import Arche.Lessons.SecondProofs.Oscillation

noncomputable section
namespace Arche.Lessons.SecondProofs.LebesgueCriterion
open Set Filter Topology RiemannIntegral.Defs Arche.Lessons.SecondProofs.Oscillation

/-- A null set: for every η there are finitely or countably many open intervals that cover it
and have a total length of at most η. -/
def Null (N : Set ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (ι : Type) (_ : Countable ι) (u v : ι → ℝ), (∀ i, u i < v i) ∧
    N ⊆ ⋃ i, Ioo (u i) (v i) ∧ Summable (fun i => v i - u i) ∧ ∑' i, (v i - u i) ≤ η

/-- The points of [a,b] at which f is not continuous. -/
def Disc (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {x | x ∈ Icc a b ∧ ¬ ContinuousWithinAt f (Icc a b) x}
/-- The points with an oscillation of at least ε. -/
def Big (f : ℝ → ℝ) (a b ε : ℝ) : Set ℝ := {x | x ∈ Icc a b ∧ ε ≤ omega f a b x}

variable {a b ε : ℝ} {f : ℝ → ℝ}

/-- Step 1. A subset of a null set is a null set. -/
theorem Null.mono {N N' : Set ℝ} (h : Null N) (s : N' ⊆ N) : Null N' := by
  intro η hη
  obtain ⟨ι,c,u,v,lt,cov,sm,le⟩ := h η hη
  exact ⟨ι,c,u,v,lt,s.trans cov,sm,le⟩

/-- Step 1. A countable union of null sets is a null set. -/
theorem Null.iUnion {N : ℕ → Set ℝ} (h : ∀ k, Null (N k)) : Null (⋃ k, N k) := by
  intro η hη
  choose ι c u v lt cov sm le using fun k => h k (η/2/2^k) (by positivity)
  have pos (k : ℕ) (i : ι k) : 0 ≤ v k i - u k i := (sub_pos.mpr (lt k i)).le
  have geo : HasSum (fun k : ℕ => η/2/2^k) η := hasSum_geometric_two' η
  have outer : Summable fun k => ∑' i, (v k i - u k i) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg (pos k)) le geo.summable
  have total : Summable (fun p : Σ k, ι k => v p.1 p.2 - u p.1 p.2) :=
    (summable_sigma_of_nonneg (fun p => pos p.1 p.2)).mpr ⟨sm,outer⟩
  refine ⟨Σ k, ι k, inferInstance, fun p => u p.1 p.2, fun p => v p.1 p.2,
    fun p => lt p.1 p.2, ?_, total, ?_⟩
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov k hk)
    exact mem_iUnion.mpr ⟨⟨k,i⟩,hi⟩
  · rw [total.tsum_sigma' sm, ← geo.tsum_eq]
    exact outer.tsum_le_tsum le geo.summable

/-- D is the union of the sets D_{1/k}. -/
lemma disc_eq (h : Bounded f a b) : Disc f a b = ⋃ k : ℕ, Big f a b (1/(k+1)) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx,d⟩
    have pos : 0 < omega f a b x :=
      omega_nonneg.lt_of_ne' fun e => d ((stepOne h hx).mpr e)
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
    exact ⟨k,hx,hk.le⟩
  · rintro ⟨k,hx,hk⟩
    refine ⟨hx,fun c => ?_⟩
    rw [(stepOne h hx).mp c] at hk
    exact absurd hk (not_le.mpr (by positivity))

lemma big_sub (h : Bounded f a b) (he : 0 < ε) : Big f a b ε ⊆ Disc f a b := by
  rintro x ⟨hx,k⟩
  refine ⟨hx,fun c => ?_⟩
  rw [(stepOne h hx).mp c] at k
  linarith

/-- Step 2. The pieces with M_i-m_i ≥ ε cover the bad points up to the points of the partition. -/
lemma badPieces (h : Bounded f a b) {c d : ℝ} (p : Partition c d)
    (ac : a ≤ c) (db : d ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (u v : ι → ℝ) (T : Finset ℝ), (∀ i, u i < v i) ∧
      ε * ∑ i, (v i - u i) ≤ upper f p - lower f p ∧
      ∀ x ∈ Icc c d, ε ≤ omega f a b x → x ∈ T ∨ ∃ i, x ∈ Ioo (u i) (v i) := by
  classical
  induction p with
  | @one c d e =>
    have H : Bounded f c d := h.sub ac db
    have M := H.bounds (left_mem_Icc.mpr e.le)
    have eq : upper f (.one e) - lower f (.one e) = (hi f c d - lo f c d) * (d-c) := by
      change hi f c d * (d-c) - lo f c d * (d-c) = _; ring
    by_cases k : ε ≤ hi f c d - lo f c d
    · refine ⟨Unit, inferInstance, fun _ => c, fun _ => d, {c,d}, fun _ => e, ?_, ?_⟩
      · rw [eq]
        simpa using mul_le_mul_of_nonneg_right k (sub_pos.mpr e).le
      · intro x hx _
        rcases hx.1.eq_or_lt with l|l
        · exact Or.inl (by simp [l])
        rcases hx.2.eq_or_lt with r|r
        · exact Or.inl (by simp [r])
        · exact Or.inr ⟨(),l,r⟩
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, {c,d}, fun i => i.elim, ?_, ?_⟩
      · rw [eq]
        simpa using mul_nonneg (by linarith) (sub_pos.mpr e).le
      · intro x hx bad
        rcases hx.1.eq_or_lt with l|l
        · exact Or.inl (by simp [l])
        rcases hx.2.eq_or_lt with r|r
        · exact Or.inl (by simp [r])
        exfalso
        have δ0 : 0 < min (x-c) (d-x) := lt_min (sub_pos.mpr l) (sub_pos.mpr r)
        have small : osc f a b x (min (x-c) (d-x)) ≤ hi f c d - lo f c d := by
          refine osc_le ⟨ac.trans hx.1,hx.2.trans db⟩ δ0 fun y _ z _ ny nz => ?_
          have inn {t : ℝ} (ht : |t-x| < min (x-c) (d-x)) : t ∈ Icc c d := by
            obtain ⟨p,q⟩ := lt_min_iff.mp ht
            obtain ⟨p1,_⟩ := abs_lt.mp p
            obtain ⟨_,q2⟩ := abs_lt.mp q
            exact ⟨by linarith,by linarith⟩
          have Y := H.bounds (inn ny)
          have Z := H.bounds (inn nz)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        exact k (bad.trans ((omega_le δ0).trans small))
  | @join c m d p q l r =>
    obtain ⟨ι,_,u,v,T,lt,sum,cov⟩ := l ac (q.lt.le.trans db)
    obtain ⟨κ,_,u',v',T',lt',sum',cov'⟩ := r (ac.trans p.lt.le) db
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim u u', Sum.elim v v', T ∪ T', ?_, ?_, ?_⟩
    · rintro (i|i); exacts [lt i,lt' i]
    · rw [Fintype.sum_sum_type, mul_add]
      change _ ≤ upper f p + upper f q - (lower f p + lower f q)
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith
    · intro x hx bad
      rcases le_total x m with k|k
      · rcases cov x ⟨hx.1,k⟩ bad with t|⟨i,hi⟩
        · exact Or.inl (Finset.mem_union_left _ t)
        · exact Or.inr ⟨.inl i,hi⟩
      · rcases cov' x ⟨k,hx.2⟩ bad with t|⟨i,hi⟩
        · exact Or.inl (Finset.mem_union_right _ t)
        · exact Or.inr ⟨.inr i,hi⟩

/-- Step 2. The set D_ε of an integrable function is a null set. -/
lemma big_null (h : Integrable f a b) (he : 0 < ε) : Null (Big f a b ε) := by
  intro η hη
  obtain ⟨p,hp⟩ := h.2 (ε*η/2) (by positivity)
  obtain ⟨ι,_,u,v,T,lt,sum,cov⟩ := badPieces (ε := ε) h.1 p le_rfl le_rfl
  have len : ∑ i, (v i - u i) ≤ η/2 := by
    refine le_of_mul_le_mul_left ?_ he
    linarith
  let r := η/(4*(T.card+1))
  have r0 : 0 < r := by positivity
  refine ⟨ι ⊕ T, inferInstance, Sum.elim u (fun t => t-r), Sum.elim v (fun t => t+r),
    ?_, ?_, Summable.of_finite, ?_⟩
  · rintro (i|t)
    · exact lt i
    · change (t:ℝ)-r < t+r; linarith
  · rintro x ⟨hx,bad⟩
    rw [mem_iUnion]
    rcases cov x hx bad with t|⟨i,hi⟩
    · exact ⟨.inr ⟨x,t⟩, by change x-r < x; linarith, by change x < x+r; linarith⟩
    · exact ⟨.inl i,hi⟩
  · rw [tsum_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, add_sub_sub_cancel, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have : (T.card:ℝ) * (r+r) ≤ η/2 := by
      have e : (T.card+1:ℝ)*(r+r) = η/2 := by unfold r; field_simp; ring
      linarith
    linarith

/-- Step 2. -/
theorem forward (h : Integrable f a b) : Null (Disc f a b) := by
  rw [disc_eq h.1]
  exact Null.iUnion fun k => big_null h (by positivity)

/-- A further point in a partition keeps properties that pass to smaller pieces. -/
lemma cutAll {P : ℝ → ℝ → Prop} (hP : ∀ x y x' y', x ≤ x' → y' ≤ y → P x y → P x' y')
    {c d m : ℝ} (p : Partition c d) (h : All P p) (l : c < m) (r : m < d) :
    ∃ (u : Partition c m) (v : Partition m d), All P u ∧ All P v := by
  induction p with
  | one e => exact ⟨.one l,.one r,hP _ _ _ _ le_rfl r.le h,hP _ _ _ _ l.le le_rfl h⟩
  | @join x y z p q L R =>
    rcases lt_trichotomy m y with e|rfl|e
    · obtain ⟨u,v,hu,hv⟩ := L h.1 l e
      exact ⟨u,v.join q,hu,hv,h.2⟩
    · exact ⟨p,q,h.1,h.2⟩
    · obtain ⟨u,v,hu,hv⟩ := R h.2 e r
      exact ⟨p.join u,v,⟨h.1,hu⟩,hv⟩

/-- Step 3. The partition P_0: no point of a finite set is inside a piece. -/
lemma endpoints (ab : a < b) (S : Finset ℝ) :
    ∃ p : Partition a b, All (fun x y => ∀ e ∈ S, e ∉ Ioo x y) p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.one ab, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert m S _ ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases k : m ∈ Ioo a b
    · obtain ⟨u,v,hu,hv⟩ := cutAll (fun x y x' y' l r H e he q =>
        H e he ⟨l.trans_lt q.1,q.2.trans_le r⟩) p hp k.1 k.2
      refine ⟨u.join v, All.imp ?_ u (All.inside u hu), All.imp ?_ v (All.inside v hv)⟩
      · rintro x y _ ⟨H,_,r⟩ e he q
        rcases Finset.mem_insert.mp he with rfl|he
        · exact absurd q.2 (not_lt.mpr r)
        · exact H e he q
      · rintro x y _ ⟨H,l,_⟩ e he q
        rcases Finset.mem_insert.mp he with rfl|he
        · exact absurd q.1 (not_lt.mpr l)
        · exact H e he q
    · refine ⟨p, All.imp ?_ p (All.inside p hp)⟩
      rintro x y _ ⟨H,l,r⟩ e he q
      rcases Finset.mem_insert.mp he with rfl|he
      · exact k ⟨l.trans_lt q.1,q.2.trans_le r⟩
      · exact H e he q

/-- Divide each piece further and add the estimates. -/
lemma assemble {P : ℝ → ℝ → Prop} (V : ℝ → ℝ)
    (H : ∀ x y, x < y → P x y → ∃ q : Partition x y, upper f q - lower f q ≤ V y - V x)
    {c d : ℝ} (p : Partition c d) (h : All P p) :
    ∃ q : Partition c d, upper f q - lower f q ≤ V d - V c := by
  induction p with
  | one e => exact H _ _ e h
  | join p q l r =>
    obtain ⟨p',hp⟩ := l h.1
    obtain ⟨q',hq⟩ := r h.2
    refine ⟨p'.join q',?_⟩
    change upper f p' + upper f q' - (lower f p' + lower f q') ≤ _
    linarith

/-- The point of [u,v] nearest to t. Its increase over a piece is the length of the common part. -/
def clamp (u v t : ℝ) : ℝ := max u (min v t)

lemma clamp_mono (u v : ℝ) : Monotone (clamp u v) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

lemma clamp_len {u v : ℝ} (h : u ≤ v) (s t : ℝ) : clamp u v t - clamp u v s ≤ v-u := by
  have a : clamp u v t ≤ v := max_le h (min_le_left _ _)
  have b : u ≤ clamp u v s := le_max_left _ _
  linarith

lemma clamp_in {u v t : ℝ} (h : u ≤ t) (k : t ≤ v) : clamp u v t = t := by
  rw [clamp, min_eq_right k, max_eq_right h]

/-- Step 3. -/
theorem backward (ab : a < b) (h : Bounded f a b) (hD : Null (Disc f a b)) :
    Integrable f a b := by
  classical
  obtain ⟨M,HM⟩ := id h
  have M0 : 0 ≤ M := (abs_nonneg _).trans (HM a (left_mem_Icc.mpr ab.le))
  refine ⟨h,fun η hη => ?_⟩
  have W : 0 < 2*M+(b-a)+1 := by linarith
  let ε := η/(2*M+(b-a)+1)
  have he : 0 < ε := by positivity
  obtain ⟨ι,_,u,v,lt,cov,sm,le⟩ := hD.mono (big_sub h he) ε he
  -- finitely many of the intervals cover D_ε
  obtain ⟨G,hG⟩ := RealLine.Compact.supremum
    (fun o : Option ι => o.elim (Big f a b ε)ᶜ (fun i => Ioo (u i) (v i))) ab.le
    (by rintro (_|i); exacts [(stepTwo h ε).isOpen_compl, isOpen_Ioo]) (by
      intro x _
      by_cases k : x ∈ Big f a b ε
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (cov k)
        exact ⟨some i,hi⟩
      · exact ⟨none,k⟩)
  let F := G.eraseNone
  have fin {x : ℝ} (hx : x ∈ Big f a b ε) : ∃ i ∈ F, x ∈ Ioo (u i) (v i) := by
    obtain ⟨_|i,hi,k⟩ := hG x hx.1
    · exact absurd hx k
    · exact ⟨i,Finset.mem_eraseNone.mpr hi,k⟩
  have total : ∑ i ∈ F, (v i - u i) ≤ ε :=
    (sm.sum_le_tsum F fun i _ => (sub_pos.mpr (lt i)).le).trans le
  -- the partition P_0 of the ends
  obtain ⟨p,hp⟩ := endpoints ab (F.image u ∪ F.image v)
  let V : ℝ → ℝ := fun t => 2*M * ∑ i ∈ F, clamp (u i) (v i) t + ε*t
  obtain ⟨q,hq⟩ := assemble (f := f) V (P := fun x y =>
      (∀ e ∈ F.image u ∪ F.image v, e ∉ Ioo x y) ∧ a ≤ x ∧ y ≤ b) (by
    rintro x y e ⟨ends,ax,yb⟩
    have grow (i : ι) (_ : i ∈ F) : 0 ≤ clamp (u i) (v i) y - clamp (u i) (v i) x :=
      sub_nonneg.mpr (clamp_mono _ _ e.le)
    have Vd : V y - V x = 2*M * ∑ i ∈ F, (clamp (u i) (v i) y - clamp (u i) (v i) x) +
        ε*(y-x) := by simp only [V, Finset.sum_sub_distrib]; ring
    have len : 0 ≤ ε*(y-x) := mul_nonneg he.le (sub_pos.mpr e).le
    rw [Vd]
    have inn {t : ℝ} (ht : t ∈ Icc x y) := HM t (Icc_subset_Icc ax yb ht)
    by_cases k : ∃ i ∈ F, u i ≤ x ∧ y ≤ v i
    · -- a piece inside a chosen interval
      obtain ⟨i,iF,l,r⟩ := k
      refine ⟨.one e,?_⟩
      have one := Finset.single_le_sum grow iF
      simp only [clamp_in (l.trans e.le) r, clamp_in l (e.le.trans r)] at one
      have gap : hi f x y - lo f x y ≤ 2*M := by
        have := hi_le (f := f) e.le (fun t ht => (abs_le.mp (inn ht)).2)
        have := le_lo (f := f) e.le (fun t ht => (abs_le.mp (inn ht)).1)
        linarith
      change hi f x y * (y-x) - lo f x y * (y-x) ≤ _
      rw [← sub_mul]
      have := mul_le_mul_of_nonneg_right gap (sub_pos.mpr e).le
      have := mul_le_mul_of_nonneg_left one (show 0 ≤ 2*M by linarith)
      linarith
    · -- a piece that meets none of them
      have away (i : ι) (hi : i ∈ F) : v i ≤ x ∨ y ≤ u i := by
        have eu := ends (u i) (Finset.mem_union_left _ (Finset.mem_image_of_mem u hi))
        have ev := ends (v i) (Finset.mem_union_right _ (Finset.mem_image_of_mem v hi))
        by_contra! c
        rcases le_or_gt (u i) x with l|l
        · rcases le_or_gt y (v i) with r|r
          · exact k ⟨i,hi,l,r⟩
          · exact ev ⟨c.1,r⟩
        · exact eu ⟨l,c.2⟩
      have good (t : ℝ) (ht : t ∈ Icc x y) : omega f a b t < ε := by
        by_contra! c
        obtain ⟨i,hi,l,r⟩ := fin (show t ∈ Big f a b ε from ⟨Icc_subset_Icc ax yb ht,c⟩)
        rcases away i hi with z|z
        · linarith [ht.1]
        · linarith [ht.2]
      obtain ⟨q,hq⟩ := stepThree h ax yb e good
      obtain ⟨q',hq'⟩ := assemble (f := f) (fun t => ε*t) (fun s t st H => ⟨.one st, by
        change hi f s t * (t-s) - lo f s t * (t-s) ≤ _
        rw [← sub_mul, ← mul_sub]
        exact mul_le_mul_of_nonneg_right (RiemannIntegral.Rules.oscillation st
          fun x hx y hy => (le_abs_self _).trans (H x hx y hy)) (sub_pos.mpr st).le⟩) q hq
      refine ⟨q',?_⟩
      have := mul_nonneg (show 0 ≤ 2*M by linarith) (Finset.sum_nonneg grow)
      linarith) p (All.inside p hp)
  refine ⟨q,hq.trans_lt ?_⟩
  have bound : ∑ i ∈ F, (clamp (u i) (v i) b - clamp (u i) (v i) a) ≤ ε :=
    (Finset.sum_le_sum fun i _ => clamp_len (lt i).le a b).trans total
  have := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*M by linarith)
  have e : ε*(2*M+(b-a)+1) = η := div_mul_cancel₀ _ W.ne'
  have Vd : V b - V a = 2*M * ∑ i ∈ F, (clamp (u i) (v i) b - clamp (u i) (v i) a) +
      ε*(b-a) := by simp only [V, Finset.sum_sub_distrib]; ring
  rw [Vd]
  linarith

/-- ana.second-proofs.lebesgue-criterion.proof, both directions, for the two equivalent forms of
integrability in ana.integral.riemann. -/
theorem lebesgue {a b : ℝ} (ab : a < b) {f : ℝ → ℝ} (h : Bounded f a b) :
    (Integrable f a b ↔ Null (Disc f a b)) ∧
    (lowerIntegral f a b = upperIntegral f a b ↔ Null (Disc f a b)) := by
  have k : Integrable f a b ↔ Null (Disc f a b) := ⟨forward,backward ab h⟩
  exact ⟨k,(criterion ab h).symm.trans k⟩

end Arche.Lessons.SecondProofs.LebesgueCriterion
