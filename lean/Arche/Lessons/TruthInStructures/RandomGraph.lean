import Mathlib
namespace Arche.Lessons.TruthInStructures.RandomGraph

open scoped Classical
variable {A : Type*} {B : Type*} {R : A → A → Prop} {S : B → B → Prop}

structure Good (R : A → A → Prop) (S : B → B → Prop) (t : Set (A × B)) : Prop where
  fin : t.Finite
  eq : ∀ p ∈ t, ∀ q ∈ t, p.1 = q.1 ↔ p.2 = q.2
  rel : ∀ p ∈ t, ∀ q ∈ t, R p.1 q.1 ↔ S p.2 q.2

lemma empty : Good R S ∅ := ⟨Set.finite_empty,by simp,by simp⟩

def Across (R : A → A → Prop) (S : B → B → Prop) :=
  ∀ t, Good R S t → ∀ a, (∀ b, (a,b) ∉ t) →
    ∃ b, ∀ p ∈ t, p.2 ≠ b ∧ (R p.1 a ↔ S p.2 b) ∧ (R a p.1 ↔ S b p.2)

lemma add (r : ∀ a, ¬ R a a) (s : ∀ b, ¬ S b b)
    (ac : Across R S) (t) (h : Good R S t) (a : A) :
    ∃ u, Good R S u ∧ t ⊆ u ∧ ∃ b, (a,b) ∈ u := by
  by_cases m : ∃ b, (a,b) ∈ t
  · exact ⟨t,h,Set.Subset.rfl,m⟩
  push Not at m
  obtain ⟨b,hb⟩ := ac t h a m
  have ne (p : A × B) (hp : p ∈ t) : p.1 ≠ a := by
    rintro e
    exact m p.2 (by rw [← e]; exact hp)
  refine ⟨insert (a,b) t,⟨h.fin.insert _,?_,?_⟩,Set.subset_insert _ _,b,Set.mem_insert _ _⟩
  · rintro p (rfl|hp) q (rfl|hq)
    · simp
    · exact iff_of_false (ne q hq).symm (hb q hq).1.symm
    · exact iff_of_false (ne p hp) (hb p hp).1
    · exact h.eq p hp q hq
  · rintro p (rfl|hp) q (rfl|hq)
    · exact iff_of_false (r _) (s _)
    · exact (hb q hq).2.2
    · exact (hb p hp).2.1
    · exact h.rel p hp q hq

lemma swap {t} (h : Good R S t) : Good S R (Prod.swap '' t) := by
  refine ⟨h.fin.image _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (h.eq _ hp _ hq).symm
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (h.rel _ hp _ hq).symm


lemma limitMap [Countable A] [Nonempty A] {t} (h : Good R S t)
    (r : ∀ a, ¬ R a a) (s : ∀ b, ¬ S b b) (ac : Across R S)
    (P : ℕ → B → Prop)
    (back : ∀ n u, Good R S u → ∃ v, Good R S v ∧ u ⊆ v ∧
      ∀ b, P n b → ∃ a, (a,b) ∈ v) :
    ∃ f : A → B, Function.Injective f ∧ (∀ x y, R x y ↔ S (f x) (f y)) ∧
      (∀ p ∈ t, f p.1 = p.2) ∧ ∀ n b, P n b → ∃ a, f a = b := by
  obtain ⟨e,he⟩ := exists_surjective_nat A
  let T := {u // Good R S u}
  have next (n : ℕ) (u : T) : ∃ v : T, u.val ⊆ v.val ∧
      (∃ b, (e n,b) ∈ v.val) ∧ ∀ b, P n b → ∃ a, (a,b) ∈ v.val := by
    obtain ⟨w,hw,i,b,m⟩ := add r s ac _ u.property (e n)
    obtain ⟨v,hv,j,l⟩ := back n w hw
    exact ⟨⟨v,hv⟩,i.trans j,⟨b,j m⟩,l⟩
  choose go spec using next
  let L : ℕ → T := Nat.rec ⟨t,h⟩ go
  have mono : Monotone (fun n => (L n).val) :=
    monotone_nat_of_le_succ fun n => (spec n (L n)).1
  have total (x) : ∃ b n, (x,b) ∈ (L n).val := by
    obtain ⟨n,rfl⟩ := he x
    obtain ⟨b,m⟩ := (spec n (L n)).2.1
    exact ⟨b,n+1,m⟩
  choose f k mem using total
  have agree (n) (p) (m : p ∈ (L n).val) : f p.1 = p.2 :=
    ((L (max (k p.1) n)).property.eq _ (mono (le_max_left _ n) (mem p.1))
      _ (mono (le_max_right (k p.1) _) m)).mp rfl
  refine ⟨f,?_,?_,agree 0,?_⟩
  · intro x y e'
    exact ((L (max (k x) (k y))).property.eq _ (mono (le_max_left _ _) (mem x))
      _ (mono (le_max_right _ _) (mem y))).mpr e'
  · intro x y
    exact (L (max (k x) (k y))).property.rel _ (mono (le_max_left _ _) (mem x))
      _ (mono (le_max_right _ _) (mem y))
  · intro n b m
    obtain ⟨a,l⟩ := (spec n (L n)).2.2 b m
    exact ⟨a,agree (n+1) (a,b) l⟩

lemma alternate [Countable A] [Nonempty A] [Countable B] [Nonempty B]
    {t} (h : Good R S t) (r : ∀ a, ¬ R a a) (s : ∀ b, ¬ S b b)
    (ac : Across R S) (bc : Across S R) :
    ∃ f : A ≃ B, (∀ x y, R x y ↔ S (f x) (f y)) ∧ ∀ p ∈ t, f p.1 = p.2 := by
  obtain ⟨e,he⟩ := exists_surjective_nat B
  have back (n : ℕ) (u) (hu : Good R S u) :
      ∃ v, Good R S v ∧ u ⊆ v ∧ ∀ b, b = e n → ∃ a, (a,b) ∈ v := by
    obtain ⟨w,hw,l,a,m⟩ := add s r bc _ (swap hu) (e n)
    refine ⟨_,swap hw,fun p hp => ⟨p.swap,l ⟨p,hp,rfl⟩,rfl⟩,?_⟩
    rintro _ rfl
    exact ⟨a,_,m,rfl⟩
  obtain ⟨f,i,j,k,l⟩ := limitMap h r s ac (fun n b => b = e n) back
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨n,rfl⟩ := he b
    exact l n _ rfl
  exact ⟨Equiv.ofBijective f ⟨i,sur⟩,j,k⟩

def EP (G : SimpleGraph A) := ∀ U W : Finset A, Disjoint U W →
  ∃ x, x ∉ U ∧ x ∉ W ∧ (∀ u ∈ U, G.Adj u x) ∧ ∀ w ∈ W, ¬ G.Adj w x

variable {G : SimpleGraph A} {H : SimpleGraph B}

lemma prescribe (h : EP H) : Across G.Adj H.Adj := by
  intro t ht a fresh
  let U := {p ∈ t | G.Adj p.1 a}
  let W := {p ∈ t | ¬ G.Adj p.1 a}
  have u : (Prod.snd '' U).Finite := (ht.fin.sep _).image _
  have w : (Prod.snd '' W).Finite := (ht.fin.sep _).image _
  have dis : Disjoint u.toFinset w.toFinset := by
    rw [Finset.disjoint_left]
    simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨p,⟨m,l⟩,rfl⟩ ⟨q,⟨n,r⟩,e⟩
    exact r (by rw [(ht.eq q n p m).mpr e]; exact l)
  obtain ⟨b,i,j,l,r⟩ := h _ _ dis
  refine ⟨b,fun p m => ?_⟩
  by_cases z : G.Adj p.1 a
  · have k := u.mem_toFinset.mpr (show p.2 ∈ Prod.snd '' U from ⟨p,⟨m,z⟩,rfl⟩)
    exact ⟨fun e => i (e ▸ k),iff_of_true z (l _ k),iff_of_true z.symm (l _ k).symm⟩
  · have k := w.mem_toFinset.mpr (show p.2 ∈ Prod.snd '' W from ⟨p,⟨m,z⟩,rfl⟩)
    exact ⟨fun e => j (e ▸ k),iff_of_false z (r _ k),
      iff_of_false (fun d => z d.symm) (fun d => r _ k d.symm)⟩

lemma infinite (h : EP G) : Infinite A := by
  constructor
  intro fin
  let := Fintype.ofFinite A
  obtain ⟨x,_,m,_⟩ := h ∅ Finset.univ (by simp)
  exact m (Finset.mem_univ _)

/-- logic.models.random-graph.proof (a,b), including the empty initial graph. -/
theorem homogeneous [Countable A] [Countable B] (g : EP G) (h : EP H)
    {t} (ht : Good G.Adj H.Adj t) :
    ∃ f : A ≃ B, (∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) ∧ ∀ p ∈ t, f p.1 = p.2 := by
  have : Infinite A := infinite g
  have : Infinite B := infinite h
  exact alternate ht (fun _ => G.loopless.irrefl _) (fun _ => H.loopless.irrefl _)
    (prescribe h) (prescribe g)

/-- logic.models.random-graph.proof (c). -/
theorem universal [Countable A] (G : SimpleGraph A) (h : EP H) :
    ∃ f : A → B, Function.Injective f ∧ ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y) := by
  cases isEmpty_or_nonempty A with
  | inl he => exact ⟨isEmptyElim,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨f,i,j,_⟩ := limitMap empty (fun _ => G.loopless.irrefl _)
      (fun _ => H.loopless.irrefl _) (prescribe h) (fun _ _ => False)
      (fun _ u hu => ⟨u,hu,Set.Subset.rfl,by simp⟩)
    exact ⟨f,i,j⟩

def binary : SimpleGraph ℕ where
  Adj i j := (i < j ∧ i ∈ j.bitIndices) ∨ (j < i ∧ j ∈ i.bitIndices)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by simp⟩

/-- logic.models.random-graph.proof, explicit graph in step 5. -/
theorem existsGraph : EP binary := by
  intro U W d
  let m := (U ∪ W).sup id + 1
  have bound (i) (h : i ∈ U ∪ W) : i < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) h)
  let L := (insert m U).sort (· ≤ ·)
  let j := (L.map (fun i => 2 ^ i)).sum
  have bits : j.bitIndices = L := Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort _)
  have mj : m ≤ j := (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.two_pow_le_of_mem_bitIndices (by rw [bits]; simp [L]))
  have lt (i) (h : i ∈ U ∪ W) := (bound i h).trans_le mj
  refine ⟨j,fun h => (lt j (Finset.mem_union_left _ h)).false,
    fun h => (lt j (Finset.mem_union_right _ h)).false,?_,?_⟩
  · intro i h
    exact Or.inl ⟨lt i (Finset.mem_union_left _ h),by rw [bits]; simp [L,h]⟩
  · intro i h e
    have q := Finset.mem_union_right U h
    rcases e with ⟨_,l⟩|⟨r,_⟩
    · simp [bits,L,(bound i q).ne,Finset.disjoint_right.mp d h] at l
    · exact (lt i q).not_gt r

open ProbabilityTheory MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Joint law on distinct unordered pairs, represented with the smaller endpoint first.
structure Coins (μ : Measure Ω) (X : Ω → SimpleGraph ℕ) : Prop where
  measurable : ∀ i j, i < j → MeasurableSet {w | (X w).Adj i j}
  law : ∀ (s : Finset (ℕ × ℕ)) (v : ℕ × ℕ → Prop), (∀ p ∈ s, p.1 < p.2) →
    μ {w | ∀ p ∈ s, (X w).Adj p.1 p.2 ↔ v p} = (1/2 : ℝ≥0∞) ^ s.card

lemma trials {E : ℕ → Set Ω} (me : ∀ i, MeasurableSet (E i))
    {p : ℝ≥0∞} (pos : p ≠ 0)
    (joint : ∀ t : Finset ℕ, μ (⋂ i ∈ t, E i) = p ^ t.card) :
    ∀ᵐ w ∂μ, ∃ i, w ∈ E i := by
  have prob (i) : μ (E i) = p := by simpa using joint {i}
  have ind : iIndepSet E μ := (iIndepSet_iff_meas_biInter me).mpr fun t => by
    simp [joint,prob]
  have miss (n) : μ (⋂ i ∈ Finset.range n, (E i)ᶜ) = (1-p)^n := by
    rw [(iIndepSet_iff E μ).mp ind (Finset.range n) (f := fun i => (E i)ᶜ)
      (fun i _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl)]
    simp [fun i => measure_compl (me i) (measure_ne_top μ _),prob]
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos))
  exact Filter.Eventually.of_forall fun n => by
    dsimp only
    rw [← miss]
    exact measure_mono fun w h => Set.mem_iInter₂.mpr fun i _ m => h ⟨i,m⟩

lemma almostEP {X : Ω → SimpleGraph ℕ} (h : Coins μ X) :
    ∀ᵐ w ∂μ, EP (X w) := by
  unfold EP
  refine ae_all_iff.mpr fun U => ae_all_iff.mpr fun W => ?_
  let K := U ∪ W
  let j := fun n => K.sup id + 1 + n
  have lt (i) (m : i ∈ K) (n) : i < j n :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) m)) (Nat.le_add_right _ _)
  let E := fun n => {w | ∀ i ∈ K, (X w).Adj i (j n) ↔ i ∈ U}
  have me (n) : MeasurableSet (E n) := by
    simp only [E,Set.ofPred_forall]
    refine MeasurableSet.biInter K.countable_toSet fun i m => ?_
    by_cases z : i ∈ U
    · simpa [z] using h.measurable i _ (lt i m n)
    · simpa [z,Set.compl_ofPred] using (h.measurable i _ (lt i m n)).compl
  have joint (t : Finset ℕ) : μ (⋂ n ∈ t, E n) =
      ((1/2 : ℝ≥0∞)^K.card)^t.card := by
    let s := K ×ˢ t.image j
    have e : (⋂ n ∈ t, E n) =
        {w | ∀ p ∈ s, (X w).Adj p.1 p.2 ↔ p.1 ∈ U} := by
      ext w
      rw [Set.mem_iInter₂]
      constructor
      · intro l p m
        obtain ⟨a,b⟩ := Finset.mem_product.mp m
        obtain ⟨n,k,r⟩ := Finset.mem_image.mp b
        rw [← r]
        exact l n k _ a
      · intro l n m i a
        exact l (i,j n) (Finset.mem_product.mpr ⟨a,Finset.mem_image_of_mem _ m⟩)
    have ok : ∀ p ∈ s, p.1 < p.2 := by
      intro p m
      obtain ⟨a,b⟩ := Finset.mem_product.mp m
      obtain ⟨n,_,r⟩ := Finset.mem_image.mp b
      exact r ▸ lt _ a n
    have inj : Function.Injective j := fun _ _ e => Nat.add_left_cancel e
    rw [e,h.law s (fun p => p.1 ∈ U) ok,← pow_mul]
    simp [s,Finset.card_image_of_injective _ inj]
  filter_upwards [trials me (pow_ne_zero _ (by norm_num)) joint] with w hw
  obtain ⟨n,m⟩ := hw
  intro d
  exact ⟨j n,fun a => (lt _ (Finset.mem_union_left W a) n).false,
    fun a => (lt _ (Finset.mem_union_right U a) n).false,
    fun i a => (m i (Finset.mem_union_left _ a)).mpr a,
    fun i a b => Finset.disjoint_right.mp d a ((m i (Finset.mem_union_right _ a)).mp b)⟩

/-- logic.models.random-graph.proof (d), fair independent edge decisions. -/
theorem almostIso {X : Ω → SimpleGraph ℕ} (h : Coins μ X) [Countable B] (r : EP H) :
    ∀ᵐ w ∂μ, ∃ f : ℕ ≃ B, ∀ i j, (X w).Adj i j ↔ H.Adj (f i) (f j) := by
  filter_upwards [almostEP h] with w hw
  obtain ⟨f,l,_⟩ := homogeneous hw r empty
  exact ⟨f,l⟩


/-- logic.models.random-graph.proof, (a)–(d). Finite isomorphisms are
represented by their graphs, with equality and adjacency reflected. -/
theorem randomGraph [Countable A] [Countable B] (G : SimpleGraph A) (H : SimpleGraph B) :
    EP binary ∧
    (EP G → EP H → ∃ f : A ≃ B, ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) ∧
    (EP H → ∀ t, Good H.Adj H.Adj t → ∃ f : B ≃ B,
      (∀ x y, H.Adj x y ↔ H.Adj (f x) (f y)) ∧ ∀ p ∈ t, f p.1 = p.2) ∧
    (EP H → ∃ f : A → B, Function.Injective f ∧ ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (X : Ω → SimpleGraph ℕ), Coins μ X →
      (∃ w, EP (X w)) ∧ (EP H →
        ∀ᵐ w ∂μ, ∃ f : ℕ ≃ B, ∀ i j, (X w).Adj i j ↔ H.Adj (f i) (f j))) := by
  refine ⟨existsGraph,?_,fun h _ ht => homogeneous h h ht,universal G,?_⟩
  · intro g h
    obtain ⟨f,l,_⟩ := homogeneous g h empty
    exact ⟨f,l⟩
  · intro Ω inst μ prob X coins
    exact ⟨(almostEP coins).exists,almostIso coins⟩

end Arche.Lessons.TruthInStructures.RandomGraph
