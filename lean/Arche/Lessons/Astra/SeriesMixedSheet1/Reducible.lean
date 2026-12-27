import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle
import Arche.Lessons.GroupSeries.InducedSeries

namespace Arche.Lessons.Astra.SeriesMixedSheet1.Reducible
open Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.GroupSeries.Defs
open scoped Pointwise
open Subgroup

variable {G : Type*} [Group G] {A B N : Subgroup G}

/-- Successive normal factors, each disjoint from the product of its predecessors. -/
def Factors (H : ℕ → Subgroup G) (r : ℕ) : Prop :=
  (∀ i, (H i).Normal) ∧ (∀ i < r, IsSimpleGroup (H i)) ∧
  ∀ i < r, prefixJoin H i ⊓ H i = ⊥

def ProductAt (P : Subgroup G) : Prop :=
  ∃ (r : ℕ) (H : ℕ → Subgroup G), Factors H r ∧ prefixJoin H r = P

def Splits (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → ∃ K, IsDirectProduct N K

def Coordinates (G : Type*) [Group G] : Prop :=
  ∀ (r : ℕ) (H : ℕ → Subgroup G), Factors H r → prefixJoin H r = ⊤ →
    ∀ N : Subgroup G, N.Normal → ∃ I : Finset (Fin r),
      IsDirectProduct N (⨆ i ∈ I, H i.val)

lemma minimal (hn : A.Normal) (hs : IsSimpleGroup A) : MinimalNormal A := by
  refine ⟨hn, (Subgroup.nontrivial_iff_ne_bot A).mp inferInstance, ?_⟩
  intro L hl le
  rcases (hl.subgroupOf A).eq_bot_or_eq_top with e|e
  · exact Or.inl ((inf_eq_left.mpr le).symm.trans (subgroupOf_eq_bot.mp e).eq_bot)
  · exact Or.inr (le_antisymm le (subgroupOf_eq_top.mp e))

lemma simple (m : MinimalNormal A) (d : IsDirectProduct A B) : IsSimpleGroup A := by
  have na := d.1
  have nb := d.2.1
  have nt : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr m.2.1
  constructor
  intro L nl
  have nl' := normalInFactorLiftsByConjugation A B d.2.2.2
    (by rw [← mul_normal, d.2.2.1, coe_top]) L
  rcases m.2.2 _ nl' (map_subtype_le L) with e|e
  · exact Or.inl (map_subtype_inj.mp (by rw [e, Subgroup.map_bot]))
  · exact Or.inr (map_subtype_inj.mp (by rw [e, Subgroup.map_top, range_subtype]))

lemma unitProduct : ProductAt (⊥ : Subgroup G) :=
  ⟨0,fun _ => ⊥,⟨fun _ => by dsimp; infer_instance, by simp, by simp⟩,by simp [prefixJoin]⟩

lemma normalProduct (p : ProductAt A) : A.Normal := by
  obtain ⟨r,H,f,rfl⟩ := p
  let : ∀ i : Fin r, (H i.val).Normal := fun i => f.1 _
  unfold prefixJoin
  infer_instance

lemma extend (p : ProductAt A) (n : B.Normal) (s : IsSimpleGroup B) (d : A ⊓ B = ⊥) :
    ProductAt (A ⊔ B) := by
  obtain ⟨r,H,⟨hn,hs,hd⟩,rfl⟩ := p
  let T := Function.update H r B
  have eq (j : ℕ) (hj : j ≤ r) : prefixJoin T j = prefixJoin H j := by
    unfold prefixJoin
    exact iSup_congr fun i => Function.update_of_ne (show i.val ≠ r by omega) _ _
  refine ⟨r+1,T,⟨?_,?_,?_⟩,?_⟩
  · intro i
    by_cases h : i = r
    · simpa [T,h] using n
    · simpa [T,h] using hn i
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · unfold T; rw [Function.update_of_ne l.ne]; exact hs i l
    · unfold T; rw [Function.update_self]; exact s
  · intro i hi
    rw [eq i (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · simpa [T,l.ne] using hd i l
    · simpa [T] using d
  · rw [prefixJoinSucc,eq _ le_rfl]
    simp [T]

lemma generates (p : ProductAt (⊤ : Subgroup G)) : Socle.soc G = ⊤ := by
  obtain ⟨r,H,f,e⟩ := p
  exact top_unique (e.ge.trans (iSup_le fun i =>
    Socle.below (minimal (f.1 _) (f.2.1 i.val i.isLt))))

lemma enlarge (nn : N.Normal) (na : A.Normal) (d : N ⊓ A = ⊥)
    (m : MinimalNormal B) (outside : ¬ B ≤ N ⊔ A) : N ⊓ (A ⊔ B) = ⊥ := by
  have nb := m.1
  have meet := (m.2.2 ((N ⊔ A) ⊓ B) inferInstance inf_le_right).resolve_right
    fun e => outside (e.ge.trans inf_le_left)
  apply bot_unique
  intro x hx
  have he : x ∈ (↑(A ⊔ B) : Set G) := hx.2
  rw [mul_normal] at he
  obtain ⟨a,ha,b,hb,e⟩ := Set.mem_mul.mp he
  have h : b ∈ (N ⊔ A) ⊓ B := by
    refine ⟨?_,hb⟩
    have ha' : a ∈ N ⊔ A := (show A ≤ N ⊔ A from le_sup_right) ha
    have hx' : x ∈ N ⊔ A := (show N ≤ N ⊔ A from le_sup_left) hx.1
    simpa [← e] using (N ⊔ A).mul_mem ((N ⊔ A).inv_mem ha') hx'
  rw [meet, mem_bot] at h
  rw [h,mul_one] at e
  exact d ▸ (show x ∈ N ⊓ A from ⟨hx.1,e ▸ ha⟩)

variable [Finite G]

lemma largest {C : Type*} [Finite C] (P : C → Prop) (w : ∃ c, P c) (size : C → ℕ) :
    ∃ c, P c ∧ ∀ b, P b → size b ≤ size c := by
  classical
  let s := (Set.toFinite {c | P c}).toFinset
  have mem (c) : c ∈ s ↔ P c := Set.Finite.mem_toFinset _
  obtain ⟨c,hc⟩ := w
  obtain ⟨a,ha,maximal⟩ := Finset.exists_max_image s size ⟨c,(mem c).mpr hc⟩
  exact ⟨a,(mem a).mp ha,fun b hb => maximal b ((mem b).mpr hb)⟩

omit [Finite G] in
lemma coordinates : Coordinates G := by
  classical
  intro r H f full N nn
  let S (I : Finset (Fin r)) := ⨆ i ∈ I, H i.val
  have hn : ∀ i : Fin r, (H i.val).Normal := fun i => f.1 _
  have norm (I) : (S I).Normal := by unfold S; infer_instance
  obtain ⟨I,di,mx⟩ := largest (fun I => N ⊓ S I = ⊥) ⟨∅, by simp [S]⟩ Finset.card
  refine ⟨I,nn,norm I,top_unique (full.ge.trans (iSup_le fun j => ?_)),di⟩
  by_cases hj : j ∈ I
  · exact (show H j.val ≤ S I from le_iSup₂ (f := fun i (_ : i ∈ I) => H i.val) j hj).trans
      le_sup_right
  by_contra outside
  have big := enlarge nn (norm I) di (minimal (hn j) (f.2.1 j.val j.isLt)) outside
  have e : S (insert j I) = S I ⊔ H j.val := by unfold S; rw [Finset.iSup_insert, sup_comm]
  exact (Finset.card_lt_card (Finset.ssubset_insert hj)).not_ge
    (mx (insert j I) (by rw [e]; exact big))

lemma fromSocle (h : Socle.soc G = ⊤) : ProductAt (⊤ : Subgroup G) := by
  classical
  let s := (Set.toFinite {M : Subgroup G | MinimalNormal M}).toFinset
  have mem (M : Subgroup G) : M ∈ s ↔ MinimalNormal M := Set.Finite.mem_toFinset _
  obtain ⟨r,H,n,m,d,e⟩ := Socle.keep s fun M hm => (mem M).mp hm
  have full : prefixJoin H r = ⊤ := e.trans ((show (⨆ M ∈ s, M) = Socle.soc G by simp only [mem, Socle.soc]).trans h)
  have ind := ((finiteFactorsRecognition H n r).mpr
    (finiteFactorsFullEarlierMeetGivesRecognition H n r full d)).1
  refine ⟨r,H,⟨n,?_,d⟩,full⟩
  intro j hj
  let i : Fin r := ⟨j,hj⟩
  let T (a : Fin r) := H a.val
  let : ∀ a : {a : Fin r // a ≠ i}, (T a.val).Normal := fun _ => n _
  apply simple (B := othersJoin T i) (m j hj)
  refine ⟨n _,by unfold othersJoin; infer_instance,top_unique (full.ge.trans ?_),ind i⟩
  apply iSup_le
  intro a
  by_cases ha : a = i
  · subst a; exact le_sup_left
  · exact (factorLeOthersJoin T ha).trans le_sup_right

lemma maximalProduct (h : Splits G) : ProductAt (⊤ : Subgroup G) := by
  obtain ⟨P,hP,mx⟩ := largest ProductAt ⟨⊥,unitProduct (G := G)⟩ (fun L => Nat.card L)
  obtain ⟨C,dc⟩ := h P (normalProduct hP)
  by_cases hc : C = ⊥
  · rwa [← dc.2.2.1,hc,sup_bot_eq]
  obtain ⟨M,hm,le⟩ := Find.least C dc.2.1 hc
  obtain ⟨K,dk⟩ := h M hm.1
  have dis : P ⊓ M = ⊥ := bot_unique ((inf_le_inf_left P le).trans_eq dc.2.2.2)
  have e := eq_of_le_of_card_ge (show P ≤ P ⊔ M from le_sup_left)
    (mx _ (extend hP hm.1 (simple hm dk) dis))
  exact (hm.2.1 ((inf_eq_right.mpr (le_sup_right.trans e.ge)).symm.trans dis)).elim

def Conclusion (G : Type*) [Group G] : Prop :=
  (ProductAt (⊤ : Subgroup G) ↔ Splits G) ∧
  (ProductAt (⊤ : Subgroup G) ↔ Socle.soc G = ⊤) ∧ Coordinates G

theorem byLargest : Conclusion G := by
  refine ⟨⟨?_,maximalProduct⟩,⟨generates,fromSocle⟩,coordinates⟩
  rintro ⟨r,H,f,e⟩ N nn
  obtain ⟨I,d⟩ := coordinates r H f e N nn
  exact ⟨_,d⟩

lemma socleSplits (h : Socle.soc G = ⊤) : Splits G := by
  intro N nn
  obtain ⟨K,⟨nk,dis⟩,mx⟩ := largest (fun K : Subgroup G => K.Normal ∧ N ⊓ K = ⊥)
    ⟨⊥,inferInstance,inf_bot_eq _⟩ (fun L => Nat.card L)
  refine ⟨K,nn,nk,top_unique (h.ge.trans (iSup₂_le fun M hm => ?_)),dis⟩
  by_contra outside
  have nm := hm.1
  have big := enlarge nn nk dis hm outside
  have e := eq_of_le_of_card_ge (show K ≤ K ⊔ M from le_sup_left)
    (mx _ ⟨inferInstance,big⟩)
  exact outside (le_sup_right.trans (e.ge.trans le_sup_right))

omit [Finite G] in
/-- Induct inside the original group. Every direct factor inherits splitting:
normal subgroups lift by conjugation and complements restrict by Dedekind. -/
lemma inheritSplit (h : Splits G) (d : IsDirectProduct A B)
    (le : N ≤ A) (hn : (N.subgroupOf A).Normal) :
    ∃ K : Subgroup G, K.Normal ∧ K ≤ A ∧ N ⊔ K = A ∧ N ⊓ K = ⊥ := by
  have na := d.1
  have nb := d.2.1
  have lift := normalInFactorLiftsByConjugation A B d.2.2.2
    (by rw [← mul_normal,d.2.2.1,coe_top]) (N.subgroupOf A)
  rw [subgroupOf_map_subtype,inf_eq_left.mpr le] at lift
  obtain ⟨C,dc⟩ := h N lift
  have nc := dc.2.1
  refine ⟨A ⊓ C,inferInstance,inf_le_left,?_,?_⟩
  · rw [← Arche.Lessons.GroupSeries.InducedSeries.dedekind le,dc.2.2.1,inf_top_eq]
  · exact bot_unique ((inf_le_inf_left N inf_le_right).trans_eq dc.2.2.2)

lemma byOrder (h : Splits G) (A : Subgroup G) (na : A.Normal) : ProductAt A := by
  by_cases ha : A = ⊥
  · rw [ha]; exact unitProduct
  obtain ⟨M,hm,le⟩ := Find.least A na ha
  obtain ⟨B,db⟩ := h A na
  obtain ⟨C,dc⟩ := h M hm.1
  obtain ⟨K,nk,inc,full,meet⟩ := inheritSplit h db le (hm.1.subgroupOf _)
  have lt : Nat.card K < Nat.card A := by
    by_contra! hge
    have e := eq_of_le_of_card_ge inc hge
    rw [e, inf_eq_left.mpr le] at meet
    exact hm.2.1 meet
  have p := byOrder h K nk
  rw [← full,sup_comm]
  exact extend p hm.1 (simple hm dc) ((inf_comm _ _).trans meet)
termination_by Nat.card A

theorem bySplitting : Conclusion G := by
  have back (h : Splits G) := byOrder h ⊤ inferInstance
  exact ⟨⟨fun p => socleSplits (generates p),back⟩,
    ⟨generates,fun h => back (socleSplits h)⟩,coordinates⟩

example [Subsingleton G] : ProductAt (⊤ : Subgroup G) := by
  rw [Subsingleton.elim (⊤ : Subgroup G) ⊥]
  exact unitProduct

end Arche.Lessons.Astra.SeriesMixedSheet1.Reducible
