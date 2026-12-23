import Mathlib
import Arche.Lessons.Simplicial.SpernerDoors

noncomputable section
namespace Arche.Lessons.Simplicial.Brouwer
open SpernerChains SpernerDoors Filter Topology Classical
-- Use the set-valued simplex for its inherited compact topology.
set_option linter.deprecated false in
abbrev Δ (I : Type) [Fintype I] := ↥(stdSimplex ℝ I)
abbrev V (I : Type) [Fintype I] := Δ I × ℕ
variable {I : Type} [Fintype I]
set_option linter.deprecated false in
def corner (i : I) : V I := (⟨_,single_mem_stdSimplex ℝ i⟩,0)
def coord (i : I) (x : V I) : ℝ := x.1.val i
def total (l : List (V I)) (i : I) := (l.map (coord i)).sum

lemma mass (l : List (V I)) : ∑ i, total l i = (l.length : ℝ) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons,Finset.sum_add_distrib,List.length_cons,
      Nat.cast_add,Nat.cast_one,coord] at *
    rw [a.1.property.2,ih,add_comm]

variable [Nonempty I]
def center (l : List (V I)) : V I :=
  if h : 0 < l.length then
    (⟨fun i => total l i / l.length, by
      constructor
      · intro i
        apply div_nonneg _ (by positivity)
        apply List.sum_nonneg
        intro x hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
        exact v.1.property.1 i
      rw [← Finset.sum_div,mass,div_self (by positivity)]⟩, l.length - 1)
  else corner (Classical.arbitrary I)

lemma mean (l : List (V I)) (h : 0 < l.length) (i : I) :
    (l.length : ℝ) * coord i (center l) = total l i := by
  simp only [center,dite_eq_left h,coord]
  field_simp

lemma flag {l : List (V I)} {n : ℕ} (hl : l.length = n)
    {p} (hp : p ∈ sd center n l) :
    p.2.map Prod.snd = (List.range n).reverse ∧
    (∀ x ∈ p.2, ∃ t : List (V I), t.Sublist l ∧ 0 < t.length ∧ x = center t) ∧
    ∀ x ∈ p.2, ∀ y ∈ p.2, ∃ s t : List (V I), s.Sublist t ∧ t.Sublist l ∧
      0 < s.length ∧ ((x = center s ∧ y = center t) ∨ (y = center s ∧ x = center t)) := by
  induction n generalizing l p with
  | zero => simp [sd,one] at hp; subst p; simp [List.eq_nil_of_length_eq_zero hl]
  | succ n ih =>
    rw [sd] at hp
    obtain ⟨q,hq,t,ht,e⟩ := bind_mem hp
    obtain ⟨v,hv,w,hw,d⟩ := bind_mem ht
    simp [one] at hw
    subst w
    obtain ⟨sub,len⟩ := facet hq
    obtain ⟨rank,mem,pair⟩ := ih (by omega) hv
    have pos : 0 < l.length := by omega
    rw [e,d]
    refine ⟨?_,?_,?_⟩
    · simp [rank,List.range_succ,center,hl]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨l,.refl _,pos,rfl⟩
      obtain ⟨u,hu,hp,rfl⟩ := mem x hx
      exact ⟨u,hu.trans sub,hp,rfl⟩
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨l,l,.refl _,.refl _,pos,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨u,hu,hp,rfl⟩ := mem _ hy
      exact ⟨u,l,hu.trans sub,.refl _,hp,.inr ⟨rfl,rfl⟩⟩
    · obtain ⟨u,hu,hp,rfl⟩ := mem _ hx
      exact ⟨u,l,hu.trans sub,.refl _,hp,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨s,t,hst,ht,hp,he⟩ := pair _ hx _ hy
    exact ⟨s,t,hst,ht.trans sub,hp,he⟩

lemma support (r : ℕ) (s : List I) {p} (hp : p ∈ rooms center r (s.map corner))
    {i : I} (hi : i ∉ s) : ∀ x ∈ p.2, coord i x = 0 := by
  induction r generalizing p with
  | zero =>
    simp [rooms,one] at hp
    subst p
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    simp [coord,corner,show i ≠ j from fun e => hi (e ▸ hj)]
  | succ r ih =>
    rw [rooms] at hp
    obtain ⟨q,hq,t,ht,e⟩ := bind_mem hp
    rw [e]
    intro x hx
    obtain ⟨u,hu,pos,rfl⟩ := (flag rfl ht).2.1 x hx
    have z : total u i = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact ih hq v (hu.subset hv)
    exact (mul_eq_zero.mp ((mean u pos i).trans z)).resolve_left (by positivity)

omit [Nonempty I] in
lemma totalBound (l : List (V I)) (i : I) (d : ℝ)
    (h : ∀ x ∈ l, coord i x ≤ d) : total l i ≤ l.length * d := by
  simpa [total] using List.sum_le_length_nsmul (l.map (coord i)) d (by
    intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy; exact h x hx)

omit [Nonempty I] in
lemma totalLower (l : List (V I)) (i : I) (d : ℝ)
    (h : ∀ x ∈ l, d ≤ coord i x) : l.length * d ≤ total l i := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,total,List.map_cons,List.sum_cons] at *
    linarith

def ratio (n : ℕ) : ℝ := ((n : ℝ) - 1) / n
def Small (l : List (V I)) (d : ℝ) :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ i, coord i x - coord i y ≤ d

lemma shrink {l s t : List (V I)} {d : ℝ} (hd : 0 ≤ d) (h : Small l d)
    (hs : s.Sublist t) (ht : t.Sublist l) (pos : 0 < s.length) (i : I) :
    |coord i (center t) - coord i (center s)| ≤ ratio l.length * d := by
  obtain ⟨u,hu⟩ := hs.exists_perm_append
  have st := hs.length_le
  have tl := ht.length_le
  have pt : 0 < t.length := by omega
  have pl : 0 < l.length := by omega
  have ps : (0:ℝ) < s.length := by positivity
  have len : (t.length : ℝ) = s.length + (u.length : ℝ) := by
    exact_mod_cast hu.length_eq.trans (List.length_append)
  have size : (u.length : ℝ) * l.length ≤ (l.length - (1:ℝ)) * t.length := by
    have a : (1:ℝ) ≤ s.length := by exact_mod_cast pos
    have b : (t.length:ℝ) ≤ l.length := by exact_mod_cast tl
    nlinarith
  have scale : (u.length : ℝ) * d ≤ ratio l.length * d * t.length := by
    unfold ratio
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right size hd]
  have add : total t i = total s i + total u i := by
    simpa [total] using (hu.map (coord i)).sum_eq
  have bounds (x) (hx : x ∈ u) :
      coord i (center s) - d ≤ coord i x ∧ coord i x ≤ coord i (center s) + d := by
    have xl := ht.subset (hu.symm.subset (List.mem_append_right s hx))
    have a := totalBound s i (coord i x + d) (fun y hy => by
      linarith [h y (ht.subset (hs.subset hy)) x xl i])
    have b := totalLower s i (coord i x - d) (fun y hy => by
      linarith [h x xl y (ht.subset (hs.subset hy)) i])
    rw [← mean s pos i] at a b
    constructor <;> apply le_of_mul_le_mul_left _ ps <;> linarith
  have a := totalBound u i _ (fun x hx => (bounds x hx).2)
  have b := totalLower u i _ (fun x hx => (bounds x hx).1)
  have eq : (t.length : ℝ) * (coord i (center t) - coord i (center s)) =
      total u i - u.length * coord i (center s) := by
    rw [mul_sub,mean t pt,add,← mean s pos,len]; ring
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show (0:ℝ) < t.length by positivity) <;> linarith

lemma rate (I : Type) [Fintype I] [Nonempty I] :
    0 ≤ ratio (Fintype.card I) ∧ ratio (Fintype.card I) < 1 := by
  have h : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold ratio
  exact ⟨div_nonneg (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

noncomputable def base (I : Type) [Fintype I] := (Finset.univ : Finset I).toList
def Room (r : ℕ) (p : Bool × List (V I)) :=
  p ∈ rooms center r ((base I).map corner)

lemma mesh {r : ℕ} {p : Bool × List (V I)} (hp : Room r p) :
    Small p.2 (ratio (Fintype.card I) ^ r) := by
  induction r generalizing p with
  | zero =>
    simp [Room,rooms,one] at hp
    subst p
    intro x _ y _ i
    rw [pow_zero]
    have hx : x.1.val i ≤ 1 := x.1.property.2 ▸
      Finset.single_le_sum (f := x.1.val) (fun j _ => x.1.property.1 j) (Finset.mem_univ i)
    exact sub_le_self _ (y.1.property.1 i) |>.trans hx
  | succ r ih =>
    unfold Room at hp
    rw [rooms] at hp
    obtain ⟨q,hq,t,ht,e⟩ := bind_mem hp
    rw [e,pow_succ']
    intro x hx y hy i
    obtain ⟨s,u,hs,hu,pos,he⟩ := (flag rfl ht).2.2 x hx y hy
    have d := shrink (pow_nonneg (rate I).1 _) (ih hq) hs hu pos i
    rw [length_room hq,List.length_map,base,Finset.length_toList,Finset.card_univ] at d
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · linarith [(abs_le.mp d).1]
    exact (abs_le.mp d).2

lemma rainbow (r : ℕ) (lab : V I → I) (h : ∀ x, 0 < coord (lab x) x) :
    ∃ p, Room r p ∧ (p.2.map lab).Perm (base I) := by
  apply (sperner center r corner lab (base I) (Finset.nodup_toList _) ?_).2
  intro t _ p hp i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  by_contra hn
  exact (h x).ne' (support r t hp hn x hx)

lemma converge (offset : ℕ) (p : ℕ → Bool × List (V I)) (hp : ∀ r, Room (r + offset) (p r))
    (x : ℕ → I → V I) (hx : ∀ r i, x r i ∈ (p r).2)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ z : Δ I, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ i, Tendsto (fun n => (x (φ (ψ n)) i).1) atTop (𝓝 z) := by
  obtain ⟨y,ψ,hψ,lim⟩ := CompactSpace.tendsto_subseq (fun n i => (x (φ n) i).1)
  have conv (i) := tendsto_pi_nhds.mp lim i
  have lim0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (rate I).1 (rate I).2).comp
    (show Tendsto (fun n => φ (ψ n) + offset) atTop atTop from
      (show StrictMono (fun n => φ (ψ n) + offset) from fun _ _ h =>
        Nat.add_lt_add_right (hφ (hψ h)) offset).tendsto_atTop)
  have le (i j k : I) : (y i).val k - (y j).val k ≤ 0 := by
    have c : Continuous (fun x : Δ I => x.val k) := (continuous_apply k).comp continuous_subtypeVal
    apply le_of_tendsto_of_tendsto' ((c.continuousAt.tendsto.comp (conv i)).sub
      (c.continuousAt.tendsto.comp (conv j))) lim0
    intro n
    exact mesh (hp (φ (ψ n))) _ (hx _ i) _ (hx _ j) k
  let a := Classical.arbitrary I
  refine ⟨y a,ψ,hψ,fun i => ?_⟩
  have eq : y a = y i := Subtype.ext (funext fun k =>
    le_antisymm (sub_nonpos.mp (le a i k)) (sub_nonpos.mp (le i a k)))
  rw [eq]
  exact conv i

omit [Nonempty I] in
lemma label (x y : Δ I) : ∃ i, 0 < x.val i ∧ y.val i ≤ x.val i := by
  by_contra! h
  have le (i) (_ : i ∈ Finset.univ) : x.val i ≤ y.val i := by
    rcases (x.property.1 i).eq_or_lt with he|hl
    · rw [← he]; exact y.property.1 i
    exact (h i hl).le
  obtain ⟨i,hi,lt⟩ := Finset.exists_lt_of_sum_lt
    (show ∑ _ : I, (0:ℝ) < ∑ j, x.val j by simp [x.property.2])
  have := Finset.sum_lt_sum le ⟨i,hi,h i lt⟩
  rw [x.property.2,y.property.2] at this
  exact lt_irrefl _ this

/-- top.simplicial.brouwer.proof, the simplex case. -/
theorem simplex (f : Δ I → Δ I) (hf : Continuous f) : ∃ x, f x = x := by
  choose lab hl using fun x : V I => label x.1 (f x.1)
  choose p hp perm using fun r => rainbow r lab (fun x => (hl x).1)
  have ex (r : ℕ) (i : I) : ∃ x ∈ (p r).2, lab x = i :=
    List.mem_map.mp ((perm r).symm.subset (by simp [base]))
  choose x hx he using ex
  obtain ⟨z,ψ,_,lim⟩ := converge 0 p hp x hx id strictMono_id
  have le (i : I) (_ : i ∈ Finset.univ) : (f z).val i ≤ z.val i := by
    have c : Continuous (fun x : Δ I => x.val i) := (continuous_apply i).comp continuous_subtypeVal
    apply le_of_tendsto_of_tendsto' ((c.comp hf).continuousAt.tendsto.comp (lim i))
      (c.continuousAt.tendsto.comp (lim i))
    intro n
    simpa only [he,Function.comp_apply,id_eq] using! (hl (x (ψ n) i)).2
  exact ⟨z,Subtype.ext (funext fun i => (Finset.sum_eq_sum_iff_of_le le).mp
    ((f z).property.2.trans z.property.2.symm) i (Finset.mem_univ _))⟩



section ConvexCase
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {J : Type} [Fintype J]

lemma projection (e : E ≃L[ℝ] EuclideanSpace ℝ J) (ne : C.Nonempty)
    (hc : IsCompact C) (hv : Convex ℝ C) :
    ∃ p : E → C, Continuous p ∧ ∀ x : C, p x = x := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let : Nonempty C := ne.to_subtype
  let d := fun (y : E) (x : C) => ‖e y - e x‖
  choose p _ hp using fun y => isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set C).Nonempty)
    (show ContinuousOn (d y) Set.univ by unfold d; fun_prop)
  have least (y : E) (x : C) : d y (p y) ≤ d y x := hp y (Set.mem_univ x)
  have unique (y : E) (x : C) (h : ∀ z, d y x ≤ d y z) : x = p y := by
    let m : C := ⟨(1/2:ℝ) • x.val + (1/2:ℝ) • (p y).val,
      hv x.property (p y).property (by norm_num) (by norm_num) (by norm_num)⟩
    have hm := h m
    have he := le_antisymm (h (p y)) (least y x)
    unfold d at hm he
    have par := parallelogram_law_with_norm ℝ (e y - e x) (e y - e (p y))
    have sum : e y - e x + (e y - e (p y)) = (2:ℝ) • (e y - e m) := by
      simp only [m,map_add,map_smul]
      module
    rw [sum,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← he] at par
    have z : ‖e y - e x - (e y - e (p y))‖ = 0 := by
      nlinarith [norm_nonneg (e y - e x)]
    exact Subtype.ext (e.injective (sub_right_injective (sub_eq_zero.mp (norm_eq_zero.mp z))))
  refine ⟨p,?_,fun x => (unique x x (by intro z; simp [d])).symm⟩
  apply continuous_iff_isClosed.mpr
  intro s hs
  apply IsSeqClosed.isClosed
  intro u y hu hy
  obtain ⟨c,φ,hφ,hc'⟩ := CompactSpace.tendsto_subseq (p ∘ u)
  have cy : c = p y := by
    apply unique
    intro z
    have h1 := e.continuous.continuousAt.tendsto.comp (hy.comp hφ.tendsto_atTop)
    have h2 := (e.continuous.comp continuous_subtypeVal).continuousAt.tendsto.comp hc'
    exact le_of_tendsto_of_tendsto' (h1.sub h2).norm (h1.sub tendsto_const_nhds).norm
      (fun n => least (u (φ n)) z)
  change p y ∈ s
  rw [← cy]
  exact hs.mem_of_tendsto hc' (Eventually.of_forall fun n => hu (φ n))

lemma enclosing (e : E ≃L[ℝ] (J → ℝ)) (hc : IsCompact C) :
    ∃ a : C → Δ (Option J), ∃ b : Δ (Option J) → E,
      Continuous a ∧ Continuous b ∧ ∀ x : C, b (a x) = x := by
  obtain ⟨R,hR,bound⟩ := (hc.image e.continuous).isBounded.exists_pos_norm_le
  let M := (Fintype.card J + (1:ℝ)) * (2*R)
  have pos : 0 < M := by unfold M; positivity
  let w := fun (x : C) (i : J) => (e x i + R) / M
  have limits (x : C) (i : J) : 0 ≤ w x i ∧ w x i ≤ 2*R/M := by
    have h := (norm_le_pi_norm (e x) i).trans (bound _ ⟨_,x.property,rfl⟩)
    rw [Real.norm_eq_abs,abs_le] at h
    exact ⟨div_nonneg (by linarith) pos.le,div_le_div_of_nonneg_right (by linarith) pos.le⟩
  let g := fun (x : C) (i : Option J) => Option.elim i (1 - ∑ j, w x j) (w x)
  have mem (x : C) : (∀ i, 0 ≤ g x i) ∧ ∑ i, g x i = 1 := by
    constructor
    · rintro (_|i)
      · change 0 ≤ 1 - ∑ j, w x j
        apply sub_nonneg.mpr
        refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (limits x j).2)).trans ?_
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ pos]
        unfold M
        linarith
      exact (limits x i).1
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  let a := fun x => (⟨g x,mem x⟩ : Δ (Option J))
  let b := fun x : Δ (Option J) => e.symm (fun i => x.val (some i) * M - R)
  refine ⟨a,b,?_,?_,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    rintro (_|i) <;> simp only [g,Option.elim,w] <;> fun_prop
  · apply e.symm.continuous.comp
    apply continuous_pi
    intro i
    exact (((continuous_apply (some i)).comp continuous_subtypeVal).mul continuous_const).sub
      continuous_const
  intro x
  apply e.injective
  simp only [b,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  change (e x i + R) / M * M - R = _
  rw [div_mul_cancel₀ _ pos.ne',add_sub_cancel_right]

/-- top.simplicial.brouwer.proof, compact convex sets in finite dimension. -/
theorem brouwer [FiniteDimensional ℝ E] (ne : C.Nonempty) (hc : IsCompact C)
    (hv : Convex ℝ C) (f : C → C) (hf : Continuous f) : ∃ x, f x = x := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨a,b,ha,hb,inv⟩ := enclosing e hc
  obtain ⟨p,hp,fix⟩ := projection (e.trans (EuclideanSpace.equiv _ ℝ).symm) ne hc hv
  obtain ⟨y,hy⟩ := simplex (a ∘ f ∘ p ∘ b) (ha.comp (hf.comp (hp.comp hb)))
  let x := p (b y)
  have eq : a (f x) = y := hy
  exact ⟨x,by calc
    f x = p (b (a (f x))) := by rw [inv,fix]
    _ = x := by rw [eq]⟩


end ConvexCase
end Arche.Lessons.Simplicial.Brouwer
