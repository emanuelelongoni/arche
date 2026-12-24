import Arche.Lessons.Degree.CompactMaps
import Arche.Lessons.Convex.Hull

/-! top.degree.kakutani.proof. -/

noncomputable section
open Set Metric Filter Topology Module
namespace Arche.Lessons.Degree.Kakutani
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Carathéodory's theorem with exactly `n+1` points, where repetitions are allowed. -/
lemma points {S : Set E} {p : E} (hp : p ∈ convexHull ℝ S) :
    ∃ (l : Fin (finrank ℝ E + 1) → ℝ) (y : Fin (finrank ℝ E + 1) → E),
      (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧ (∀ j, y j ∈ S) ∧ ∑ j, l j • y j = p := by
  classical
  obtain ⟨α,_,z,I,x,card,hz,hx,one,sum⟩ := Convex.Hull.small hp
  obtain ⟨i₀,h₀⟩ : I.Nonempty := by
    by_contra n
    rw [Finset.not_nonempty_iff_eq_empty.mp n, Finset.sum_empty] at one
    exact zero_ne_one one
  obtain ⟨e⟩ : Nonempty (I ↪ Fin (finrank ℝ E + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card)
  let l := Function.extend e (fun i => x i) 0
  let y := Function.extend e (fun i => z i) fun _ => z i₀
  have le (i) : l (e i) = x i := e.injective.extend_apply _ _ _
  have ye (i) : y (e i) = z i := e.injective.extend_apply _ _ _
  have out (j) (h : ¬ ∃ i, e i = j) : l j = 0 := Function.extend_apply' _ _ _ h
  have tot {V : Type} [AddCommGroup V] [Module ℝ V] (f : Fin (finrank ℝ E + 1) → V) :
      ∑ j, l j • f j = ∑ i : I, x i • f (e i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · simp [Finset.sum_map, le]
    · intro j _ h
      rw [out j (by simpa using h), zero_smul]
  refine ⟨l,y,fun j => ?_,?_,fun j => ?_,?_⟩
  · by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [le]; exact hx i i.2
    · rw [out j h]
  · have := tot fun _ => (1:ℝ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, Finset.sum_coe_sort I x, one]
  · by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [ye]; exact hz i i.2
    · rw [show y j = z i₀ from Function.extend_apply' _ _ _ h]
      exact hz i₀ h₀
  · rw [tot]
    simp only [ye]
    rw [Finset.sum_coe_sort I fun i => x i • z i, sum]

/-- top.degree.kakutani.proof, step 1. A point that is a mean of values at close places. -/
theorem interpolation {K : Set E} (ne : K.Nonempty) (hK : IsCompact K) (cv : Convex ℝ K)
    {F : E → Set E} (hF : ∀ x ∈ K, F x ⊆ K ∧ (F x).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, ∃ (l : Fin (finrank ℝ E + 1) → ℝ) (z y : Fin (finrank ℝ E + 1) → E),
      (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧ (∀ j, z j ∈ K ∧ y j ∈ F (z j) ∧ dist (z j) x < ε) ∧
      x = ∑ j, l j • y j := by
  choose! c hc using fun x hx => (hF x hx).2
  obtain ⟨t,ht,_,P,cP,hP⟩ := CompactMaps.average hK hε c
  have mP (x) (hx : x ∈ K) : P x ∈ K := by
    apply convexHull_min _ cv (hP x hx)
    rintro _ ⟨z,hz,rfl⟩
    exact (hF z (ht hz.1)).1 (hc z (ht hz.1))
  obtain ⟨⟨x,hx⟩,fix⟩ := Simplicial.Brouwer.brouwer ne hK cv (fun x : K => ⟨P x,mP x x.2⟩)
    ((continuousOn_iff_continuous_domRestrict.mp cP).subtype_mk _)
  have fix : P x = x := congrArg Subtype.val fix
  have h := hP x hx
  rw [fix] at h
  obtain ⟨l,y,hl,one,hy,sum⟩ := points h
  choose z hz e using hy
  exact ⟨x,hx,l,z,y,hl,one,fun j => ⟨ht (hz j).1,e j ▸ hc _ (ht (hz j).1),(hz j).2⟩,sum.symm⟩

/-- top.degree.kakutani.proof. Kakutani's fixed point theorem. -/
theorem kakutani {K : Set E} (ne : K.Nonempty) (hK : IsCompact K) (cv : Convex ℝ K)
    {F : E → Set E} (hF : ∀ x ∈ K, F x ⊆ K ∧ (F x).Nonempty ∧ Convex ℝ (F x))
    (cl : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ F p.1}) : ∃ x ∈ K, x ∈ F x := by
  obtain ⟨ε,_,pε,lε⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x hx l z y hl one hz sum using fun m : ℕ =>
    interpolation ne hK cv (fun x hx => ⟨(hF x hx).1,(hF x hx).2.1⟩) (pε m)
  -- one subsequence for the points, the weights and the values
  let C : Set (E × (Fin (finrank ℝ E + 1) → ℝ) × (Fin (finrank ℝ E + 1) → E)) :=
    K ×ˢ (univ.pi fun _ => Icc 0 1) ×ˢ (univ.pi fun _ => K)
  have cC : IsCompact C := hK.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_univ_pi fun _ => hK))
  obtain ⟨⟨a,w,v⟩,ha,φ,mono,lim⟩ := cC.tendsto_subseq (x := fun m => (x m, l m, y m)) (by
    intro m
    refine ⟨hx m, fun j _ => ⟨hl m j,?_⟩, fun j _ => (hF _ (hz m j).1).1 (hz m j).2.1⟩
    rw [← one m]
    exact Finset.single_le_sum (fun i _ => hl m i) (Finset.mem_univ j))
  have lx : Tendsto (fun m => x (φ m)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp lim
  have ll (j) : Tendsto (fun m => l (φ m) j) atTop (𝓝 (w j)) :=
    (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto (a,w,v)).comp lim
  have ly (j) : Tendsto (fun m => y (φ m) j) atTop (𝓝 (v j)) :=
    (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto (a,w,v)).comp lim
  have lz (j) : Tendsto (fun m => z (φ m) j) atTop (𝓝 a) :=
    CompactMaps.closeLimit lx (lε.comp mono.tendsto_atTop) fun m => (hz (φ m) j).2.2
  -- the graph is closed
  have mem (j) : v j ∈ F a := (cl.mem_of_tendsto ((lz j).prodMk_nhds (ly j))
    (Eventually.of_forall fun m => ⟨(hz (φ m) j).1,(hz (φ m) j).2.1⟩)).2
  have aK : a ∈ K := ha.1
  have total : ∑ j, w j = 1 := tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => ll j)
    (by simp only [one]; exact tendsto_const_nhds)
  have eq : a = ∑ j, w j • v j := tendsto_nhds_unique lx (by
    have := tendsto_finsetSum Finset.univ fun j _ => (ll j).smul (ly j)
    refine this.congr fun m => (sum (φ m)).symm)
  refine ⟨a,aK,?_⟩
  have := (hF a aK).2.2.sum_mem (t := Finset.univ) (fun j _ => (ha.2.1 j (mem_univ j)).1) total
    fun j _ => mem j
  rwa [← eq] at this

end Arche.Lessons.Degree.Kakutani
