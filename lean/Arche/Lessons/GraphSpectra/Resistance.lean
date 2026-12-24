import Mathlib
import Arche.Lessons.GraphSpectra.CancellingCycles

open Matrix SimpleGraph
namespace Arche.Lessons.GraphSpectra.Resistance

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

def current : V → ℝ := Pi.single a 1 - Pi.single b 1

lemma pairing (x : V → ℝ) : x ⬝ᵥ current a b = x a - x b := by
  simp [current, dotProduct_sub, dotProduct_single]

/-- comb.spectra.resistance.proof (a). Symmetry identifies the annihilator
of the range with the kernel, which consists of constant vectors. -/
theorem voltage (hc : G.Connected) :
    ∃ p : V → ℝ, G.lapMatrix ℝ *ᵥ p = current a b ∧
      ∀ q, G.lapMatrix ℝ *ᵥ q = current a b → ∃ c : ℝ, ∀ i, q i = p i + c := by
  let L := G.lapMatrix ℝ
  have hr : current a b ∈ LinearMap.range L.mulVecLin := by
    by_contra hn
    obtain ⟨f, hf, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let x : V → ℝ := fun i => f (Pi.single i 1)
    have rep (y : V → ℝ) : f y = x ⬝ᵥ y := by
      have hy : (∑ i, y i • (Pi.single i 1 : V → ℝ)) = y := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [← hy]
      simp [map_sum, dotProduct, x, mul_comm]
    have ker : L *ᵥ x = 0 := by
      ext i
      let e : V → ℝ := Pi.single i 1
      have h : f (L *ᵥ e) ∈ (LinearMap.range L.mulVecLin).map f :=
        ⟨_, ⟨e, rfl⟩, rfl⟩
      rw [hz, Submodule.mem_bot, rep, (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm] at h
      simpa [e, single_dotProduct] using h
    apply hf
    rw [rep, pairing, sub_eq_zero]
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp ker) a b (hc a b)
  obtain ⟨p, hp⟩ := hr
  change L *ᵥ p = current a b at hp
  refine ⟨p, hp, fun q hq => ⟨q b - p b, fun i => ?_⟩⟩
  have hk : L *ᵥ (q - p) = 0 := by rw [mulVec_sub, hp, show L *ᵥ q = _ from hq, sub_self]
  have h := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hk) i b (hc i b)
  simp only [Pi.sub_apply] at h
  linarith

/-- comb.spectra.resistance.proof (c). Count incidences after identifying
the separating forests with trees containing each given edge. -/
theorem sumShares {E T : Type} [Fintype E] [DecidableEq E] [Fintype T] [Nonempty T]
    (edges : T → Finset E) (n : ℕ) (size : ∀ t, (edges t).card = n-1) :
    (∑ e : E, ((Finset.univ.filter fun t => e ∈ edges t).card : ℝ) /
      Fintype.card T) = ((n-1 : ℕ) : ℝ) := by
  have h (e : E) : ((Finset.univ.filter fun t => e ∈ edges t).card : ℝ) =
      ∑ t, if e ∈ edges t then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]; simp
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_comm]
  have row (t : T) : (∑ e, if e ∈ edges t then (1:ℝ) else 0) = ((n-1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    simp [size]
  simp_rw [row]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀]
  positivity

open Finset CancellingCycles
noncomputable section
open scoped Classical
def w (G : SimpleGraph V) (e : Sym2 V) : ℝ := if e ∈ G.edgeSet then 1 else 0
def mergeW (w : Sym2 V → ℝ) (a b : V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y =>
    if x = a then (if y = b then 1 else 0)
    else if y = a then (if x = b then 1 else 0)
    else w s(x,y) + (if x = b then w s(a,y) else 0) + (if y = b then w s(x,a) else 0),
    by intro x y; simp only [Sym2.eq_swap (a := y) (b := x)]
       have h := Sym2.eq_swap (a := a) (b := x)
       have k := Sym2.eq_swap (a := a) (b := y)
       split_ifs <;> first | rfl | grind⟩

lemma diagonalMerge (u : Sym2 V → ℝ) (ne : a ≠ b) {x : V} (ha : x ≠ a) (hb : x ≠ b) :
    lap (mergeW u a b) x x = lap u x x := by
  simp only [lap,of_apply,ite_true]
  have e (z : V) : (if x = z then 0 else mergeW u a b s(x,z)) =
      (if x = z then 0 else u s(x,z)) - (if z = a then u s(x,a) else 0) +
        (if z = b then u s(x,a) else 0) := by
    by_cases h : z = a
    · subst z; simp [mergeW,ha,hb,ne]
    by_cases h' : x = z
    · subst z; simp [ha,hb]
    simp [mergeW,ha,hb,h,h']
  simp_rw [e]
  simp [sum_add_distrib,sum_sub_distrib]

lemma doubleMinor (u : Sym2 V → ℝ) (ne : a ≠ b) :
    ((pinned (lap u) b).updateCol a (Pi.single a 1)).det =
      (pinned (lap (mergeW u a b)) b).det := by
  rw [det_apply',det_apply']
  apply sum_congr rfl
  intro σ _
  by_cases hb : σ b = b
  · by_cases ha : σ a = a
    · congr 1
      apply prod_congr rfl
      intro i _
      by_cases ia : i = a
      · subst i
        simp [pinned,ha,ne,lap,mergeW]
        rw [sum_eq_single b] <;> simp_all
      by_cases ib : i = b
      · subst i; simp [pinned,hb,ne.symm]
      have xa : σ i ≠ a := fun e => ia (σ.injective (e.trans ha.symm))
      have xb : σ i ≠ b := fun e => ib (σ.injective (e.trans hb.symm))
      simp only [updateCol_apply,ite_eq_right ia,pinned,of_apply,ite_eq_right xb]
      by_cases h : σ i = i
      · rw [h]; exact (diagonalMerge a b u ne ia ib).symm
      simp [lap,mergeW,h,ia,ib,xa,xb]
    · have h : σ a ≠ b := fun e => ne (σ.injective (e.trans hb.symm))
      rw [prod_eq_zero (mem_univ a) (by simp [ha]),
        prod_eq_zero (mem_univ a) (by simp [pinned,h,lap,mergeW,ha])]
  · let i := σ.symm b
    have e : σ i = b := σ.apply_symm_apply _
    have h : b ≠ i := by intro a; exact hb (a.symm ▸ e)
    rw [prod_eq_zero (mem_univ i) (by simp [updateCol_apply,e,ne.symm,pinned,h]),
      prod_eq_zero (mem_univ i) (by simp [pinned,e,h])]

def collapse (a b : V) (f : V → V) (x : V) := if f x = a then b else f x

lemma transfer {f g : V → V} (ne : a ≠ b) (h : f ∈ parents b)
    (ga : g a = b) (gb : g b = b)
    (same : ∀ x, f x = g x ∨ g x = a ∨ g x = b) : g ∈ parents b := by
  obtain ⟨good,fix⟩ := memParents.mp h
  apply memParents.mpr
  have eq (x) : g x = x ↔ x = b := by
    specialize fix x
    specialize same x
    grind
  refine ⟨?_,eq⟩
  intro P base step
  have pb := base b gb
  have pa := step a (by grind) (ga.symm ▸ pb)
  apply good
  · intro x hx; rwa [(fix x).mp hx]
  · intro x hx ih
    apply step x (by rw [Ne,eq]; exact mt (fix x).mpr hx)
    specialize same x
    grind

def lifts (a b x z : V) : Finset V :=
  if x = a ∨ x = b then (if z = b then {b} else ∅)
  else if z = b then {a,b} else if z = a then ∅ else {z}

def termW (u : Sym2 V → ℝ) (a b x y : V) :=
  if x = a ∨ x = b then 1 else u s(x,y)

lemma lifted (ne : a ≠ b) {g : V → V} (hg : g ∈ parents b) :
    Fintype.piFinset (fun x => lifts a b x (g x)) =
      ((parents b).filter fun f => f a = b).filter fun f => collapse a b f = g := by
  ext f
  simp only [Fintype.mem_piFinset,mem_filter]
  constructor
  · intro h
    have e (x) : (x = a ∨ x = b → f x = b) ∧ collapse a b f x = g x := by
      specialize h x
      simp only [lifts] at h
      unfold collapse
      split_ifs at h <;> simp only [mem_insert,mem_singleton,notMem_empty] at h <;> grind
    have fa := (e a).1 (.inl rfl)
    exact ⟨⟨transfer a b ne hg fa ((e b).1 (.inr rfl)) (by
      intro x; have := (e x).2; unfold collapse at this; grind),fa⟩,funext fun x => (e x).2⟩
  · rintro ⟨⟨hf,fa⟩,rfl⟩ x
    have fb := ((memParents.mp hf).2 b).mpr rfl
    unfold lifts collapse
    split_ifs <;> simp <;> grind

lemma expanded (u : Sym2 V → ℝ) (ne : a ≠ b) :
    trees (mergeW u a b) =
      ∑ f ∈ (parents b).filter (fun f => f a = b), ∏ x, termW u a b x (f x) := by
  have sub : ∀ f ∈ (parents b).filter (fun f => f a = b), collapse a b f ∈ parents b := by
    intro f hf
    obtain ⟨h,ha⟩ := mem_filter.mp hf
    have hb := ((memParents.mp h).2 b).mpr rfl
    exact transfer a b ne h (by simp [collapse,ha,ne.symm]) (by simp [collapse,hb,ne.symm])
      (by intro x; unfold collapse; grind)
  rw [byParents _ b,← sum_fiberwise_of_maps_to sub]
  apply sum_congr rfl
  intro g hg
  rw [← lifted a b ne hg,← prod_univ_sum]
  apply prod_congr rfl
  intro x _
  have hb := ((memParents.mp hg).2 b).mpr rfl
  by_cases h : x = b
  · subst x; simp [weight,lifts,hb,termW]
  by_cases ha : x = a
  · subst x; simp [weight,lifts,mergeW,ne,termW]; split <;> simp
  by_cases e : g x = b
  · simp [weight,lifts,mergeW,ha,h,e,ne.symm,ne,termW,add_comm]
  by_cases d : g x = a <;> simp [weight,lifts,mergeW,ha,h,e,d,ne,termW]

def forests (G : SimpleGraph V) (a b : V) := univ.filter fun H : SimpleGraph V =>
  H ≤ G ∧ H.IsAcyclic ∧ Nat.card H.ConnectedComponent = 2 ∧ ¬ H.Reachable a b

omit [DecidableRel G.Adj] in
lemma forest_iff (ne : a ≠ b) (H : SimpleGraph V) :
    H ∈ forests G a b ↔ H ≤ G ∧ ¬H.Adj a b ∧ (H ⊔ edge a b).IsTree := by
  simp only [forests,mem_filter,mem_univ,true_and,isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
    isAcyclic_sup_fromEdgeSet_iff]
  have edges : (H ⊔ edge a b).edgeSet = insert s(a,b) H.edgeSet := by
    rw [edgeSet_sup,edgeSet_edge]
    ext e
    by_cases h : e = s(a,b)
    · subst e; simp [Sym2.diagSet,ne]
    simp [h]
  rw [edges]
  by_cases h : H.Adj a b
  · simp [h,h.reachable]
  rw [Set.ncard_insert_of_notMem (show s(a,b) ∉ H.edgeSet from h)]
  by_cases ac : H.IsAcyclic
  · have := ac.ncard_edgeSet_add_card_connectedComponent
    have e : Nat.card H.ConnectedComponent = 2 ↔ H.edgeSet.ncard + 1 + 1 = Nat.card V := by omega
    simp only [ac,h,ne,e]; tauto
  simp [ac]

omit [Fintype V] [DecidableEq V] in
lemma restore (H : SimpleGraph V) (h : ¬ H.Adj a b) :
    (H ⊔ edge a b) \ edge a b = H := by
  ext x y
  rw [sdiff_adj,sup_adj,edge_adj]
  have := mt Adj.symm h
  grind

omit [Fintype V] [DecidableEq V] in
lemma cut (H : SimpleGraph V) (ne : a ≠ b) :
    ¬ (H \ edge a b).Adj a b := by simp [sdiff_adj,edge_adj,ne]

lemma parent_iff {f : V → V} (hf : f ∈ parents b) (ne : a ≠ b) :
    (underlying f).Adj a b ↔ f a = b := by
  rw [← mem_edgeSet,← mem_edgeFinset,undEdges]
  have fb := ((memParents.mp hf).2 b).mpr rfl
  simp only [mem_image,active,mem_filter,mem_univ,true_and,Sym2.eq_iff]
  grind

omit [DecidableRel G.Adj] in
lemma allowed {f : V → V} (hf : f ∈ parents b) (fa : f a = b) :
    underlying f \ edge a b ≤ G ↔ ∀ x, x ≠ a → x ≠ b → G.Adj x (f x) := by
  have fix := (memParents.mp hf).2
  constructor
  · intro h x ha hb
    apply h
    rw [sdiff_adj,edge_adj]
    exact ⟨parentEdge (mt (fix x).mp hb),by simp [ha,hb]⟩
  · intro h x y he
    rw [sdiff_adj,edge_adj,← mem_edgeSet,← mem_edgeFinset,undEdges,mem_image] at he
    obtain ⟨⟨z,hz,e⟩,no⟩ := he
    have nz := (mem_filter.mp hz).2
    have zb := mt (fix z).mpr nz
    rw [Sym2.eq_iff] at e
    have za : z ≠ a := by grind
    have adj := h z za zb
    have := adj.symm
    grind

omit [DecidableRel G.Adj] in
lemma forestCount (ne : a ≠ b) :
    trees (mergeW (w G) a b) = ((forests G a b).card:ℝ) := by
  rw [expanded a b _ ne]
  let S := (parents b).filter fun f => f a = b
  let ok (f : V → V) := underlying f \ edge a b ≤ G
  have term (f) (hf : f ∈ S) :
      ∏ x, termW (w G) a b x (f x) = if ok f then 1 else 0 := by
    obtain ⟨h,fa⟩ := mem_filter.mp hf
    by_cases e : ok f
    · rw [ite_eq_left e]
      apply prod_eq_one
      intro x _
      by_cases t : x = a ∨ x = b
      · simp [termW,t]
      push Not at t
      simp [termW,w,t.1,t.2,(allowed G a b h fa).mp e x t.1 t.2]
    rw [ite_eq_right e]
    unfold ok at e
    rw [allowed G a b h fa] at e
    push Not at e
    obtain ⟨x,ha,hb,hx⟩ := e
    exact prod_eq_zero (mem_univ x) (by simp [termW,w,ha,hb,hx])
  rw [sum_congr (s₁ := S) rfl term,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun f _ => underlying f \ edge a b)
  · intro f hf
    obtain ⟨h,o⟩ := mem_filter.mp hf
    obtain ⟨p,fa⟩ := mem_filter.mp h
    apply (forest_iff G a b ne _).mpr
    refine ⟨o,cut a b _ ne,?_⟩
    rw [sdiff_sup_cancel ((edge_le_iff _).mpr (.inr ((parent_iff a b p ne).mpr fa)))]
    exact rooted (memParents.mp p).1 b (memParents.mp p).2
  · intro f hf g hg e
    obtain ⟨p,fa⟩ := mem_filter.mp (mem_filter.mp hf).1
    obtain ⟨q,ga⟩ := mem_filter.mp (mem_filter.mp hg).1
    have eq := congrArg (fun H => H ⊔ edge a b) e
    rw [sdiff_sup_cancel ((edge_le_iff _).mpr (.inr ((parent_iff a b p ne).mpr fa))),
      sdiff_sup_cancel ((edge_le_iff _).mpr (.inr ((parent_iff a b q ne).mpr ga)))] at eq
    exact uniqueParent (memParents.mp p).1 (fun x hx =>
      ((memParents.mp q).2 x).mpr (((memParents.mp p).2 x).mp hx)) eq.le
  · intro H h
    obtain ⟨le,no,tr⟩ := (forest_iff G a b ne H).mp h
    obtain ⟨f,g,fix,e⟩ := orient _ tr b
    have p := memParents.mpr ⟨g,fix⟩
    have fa := (parent_iff a b p ne).mp (by rw [e]; simp [edge_adj,ne])
    have eq : underlying f \ edge a b = H := by rw [e,restore a b H no]
    exact ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨p,fa⟩,by unfold ok; rwa [eq]⟩,eq⟩

abbrev Tree (G : SimpleGraph V) := {T : {H : SimpleGraph V // H.IsTree} // T.val ≤ G}
lemma lapW : G.lapMatrix ℝ = lap (w G) := by
  ext x y
  by_cases h : x = y
  · subst y
    have e (z) : (if x = z then (0:ℝ) else w G s(x,z)) =
        if G.Adj x z then 1 else 0 := by
      by_cases a : x = z <;> simp [a,w]
    simp only [lap,of_apply,ite_true,e]
    simp [lapMatrix,degMatrix,adjMatrix_apply,
      show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp]
  · simp [lap,lapMatrix,degMatrix,adjMatrix_apply,h,w]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma inhabited (hc : G.Connected) : Nonempty (Tree G) := by
  obtain ⟨T,le,tr⟩ := hc.exists_isTree_le
  exact ⟨⟨⟨T,tr⟩,le⟩⟩

/-- comb.spectra.resistance.proof (b). Ground b by its unit row, use Cramer,
then expand the weighted contraction with a retained as a unit leaf. -/
theorem resistance (hc : G.Connected) (ne : a ≠ b) (p : V → ℝ)
    (hp : G.lapMatrix ℝ *ᵥ p = current a b) :
    p a - p b = ((forests G a b).card:ℝ) / Fintype.card (Tree G) := by
  let q := p - (fun _ : V => p b)
  have ker : G.lapMatrix ℝ *ᵥ (fun _ : V => p b) = 0 :=
    G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mpr (by intros; rfl)
  have eq : G.lapMatrix ℝ *ᵥ q = current a b := by
    unfold q; rw [mulVec_sub,hp,ker,sub_zero]
  let A := pinned (lap (w G)) b
  have sys : A *ᵥ q = Pi.single a 1 := by
    funext x
    by_cases h : x = b
    · subst x; simp [A,mulVec,dotProduct,pinned,q,ne.symm]
    rw [lapW G] at eq
    simpa [A,mulVec,dotProduct,pinned,h,current] using congrFun eq x
  have det : A.det = (Fintype.card (Tree G):ℝ) := by
    unfold A
    rw [expansion]
    rw [← Nat.card_eq_fintype_card]
    unfold Tree
    rw [← CancellingCycles.spanning]
    congr 1
  have := inhabited G hc
  have pos : 0 < A.det := by rw [det]; positivity
  have cr : A.cramer (Pi.single a 1) = A.det • q := by
    rw [← sys,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have atA := congrFun cr a
  rw [cramer_apply,Pi.smul_apply,smul_eq_mul] at atA
  rw [← det,eq_div_iff pos.ne',mul_comm,← forestCount G a b ne,← expansion _ b,
    ← doubleMinor a b _ ne]
  exact atA.symm

def edges (G : SimpleGraph V) (t : Tree G) : Finset G.edgeSet :=
  univ.filter fun e => e.val ∈ t.val.val.edgeSet

omit [DecidableRel G.Adj] in
lemma share (h : G.Adj a b) :
    (forests G a b).card =
      (univ.filter fun t : Tree G => (⟨s(a,b),h⟩ : G.edgeSet) ∈ edges G t).card := by
  have ne := h.ne
  have add (H) (p : H ∈ forests G a b) : H ⊔ edge a b ≤ G :=
    sup_le ((forest_iff G a b ne H).mp p).1 ((edge_le_iff G).mpr (.inr h))
  apply card_bij (fun H p => (⟨⟨H ⊔ edge a b,((forest_iff G a b ne H).mp p).2.2⟩,
    add H p⟩ : Tree G))
  · intro H p
    simp [edges,edge_adj,ne]
  · intro H p K q eq
    have e := congrArg (fun t : Tree G => t.val.val \ edge a b) eq
    change (H ⊔ edge a b) \ edge a b = (K ⊔ edge a b) \ edge a b at e
    rwa [restore a b H ((forest_iff G a b ne H).mp p).2.1,
      restore a b K ((forest_iff G a b ne K).mp q).2.1] at e
  · intro t ht
    have adj : t.val.val.Adj a b := by simpa [edges] using ht
    have eq := sdiff_sup_cancel ((edge_le_iff t.val.val).mpr (.inr adj))
    refine ⟨t.val.val \ edge a b,(forest_iff G a b ne _).mpr
      ⟨sdiff_le.trans t.property,cut a b _ ne,by rw [eq]; exact t.val.property⟩,?_⟩
    exact Subtype.ext (Subtype.ext eq)

/-- comb.spectra.resistance.proof (c). The drop for an edge equals its
inclusion share. -/
theorem edgeDrop (hc : G.Connected) (h : G.Adj a b) (p : V → ℝ)
    (hp : G.lapMatrix ℝ *ᵥ p = current a b) :
    p a - p b = ((univ.filter fun t : Tree G =>
      (⟨s(a,b),h⟩ : G.edgeSet) ∈ edges G t).card : ℝ) / Fintype.card (Tree G) := by
  rw [resistance G a b hc h.ne p hp,share G a b h]

/-- comb.spectra.resistance.proof (c). Simultaneously realise the voltage
drops on all unordered edges and sum them by tree incidences. -/
theorem total (hc : G.Connected) :
    ∃ R : G.edgeSet → ℝ, (∀ a b (h : G.Adj a b) (p : V → ℝ),
      G.lapMatrix ℝ *ᵥ p = current a b → R ⟨s(a,b),h⟩ = p a - p b) ∧
      ∑ e, R e = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have := inhabited G hc
  refine ⟨fun e => ((univ.filter fun t : Tree G => e ∈ edges G t).card : ℝ) /
    Fintype.card (Tree G),fun a b h p hp => (edgeDrop G a b hc h p hp).symm,
    sumShares (edges G) _ ?_⟩
  intro t
  have eq : (edges G t).card = t.val.val.edgeFinset.card := by
    apply card_bij (fun e _ => e.val)
    · intro e he; exact mem_edgeFinset.mpr (mem_filter.mp he).2
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro e he
      have p := mem_edgeFinset.mp he
      exact ⟨⟨e,edgeSet_mono t.property p⟩,by simp [edges,p],rfl⟩
  have size := t.val.property.card_edgeFinset
  omega


/-- comb.spectra.resistance.proof. Existence, uniqueness modulo constants,
the separating forest quotient, edge shares and their sum. -/
theorem network (hc : G.Connected) (ne : a ≠ b) :
    (∃ p : V → ℝ, G.lapMatrix ℝ *ᵥ p = current a b ∧
      (∀ q, G.lapMatrix ℝ *ᵥ q = current a b → ∃ c : ℝ, ∀ i, q i = p i + c) ∧
      p a - p b = ((forests G a b).card:ℝ) / Fintype.card (Tree G) ∧
      ∀ h : G.Adj a b, p a - p b = ((univ.filter fun t : Tree G =>
        (⟨s(a,b),h⟩ : G.edgeSet) ∈ edges G t).card : ℝ) / Fintype.card (Tree G)) ∧
    ∃ R : G.edgeSet → ℝ, (∀ x y (h : G.Adj x y) (p : V → ℝ),
      G.lapMatrix ℝ *ᵥ p = current x y → R ⟨s(x,y),h⟩ = p x - p y) ∧
      ∑ e, R e = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨p,hp,u⟩ := voltage G a b hc
  exact ⟨⟨p,hp,u,resistance G a b hc ne p hp,fun h => edgeDrop G a b hc h p hp⟩,total G hc⟩

end
end Arche.Lessons.GraphSpectra.Resistance
