import Arche.Lessons.TopologicalCombinatorics.Shared
import Arche.Lessons.Graphs.Girth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! comb.topological.false-sharp.witness: a graph without cycles of length four has no covering
of a sphere of dimension two or more as in `comb.topological.sphere-bound`. -/

noncomputable section
open Set Metric Filter Topology
namespace Arche.Lessons.TopologicalCombinatorics.FalseSharp
open Shared

/-- The refuted claim, comb.topological.false-sharp. -/
def Claim : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (d : ℕ), 1 ≤ d → ¬G.Colorable (d+1) →
    ∃ U : V → Set (S d), (∀ v, IsOpen (U v)) ∧ ⋃ v, U v = univ ∧
      ∀ v w, (∃ x, x ∈ U v ∧ -x ∈ U w) → G.Adj v w

/-- Continuous functions with the sum one that vanish outside the sets of the covering. -/
lemma partition {V : Type*} [Fintype V] {d : ℕ} {U : V → Set (S d)} (oU : ∀ v, IsOpen (U v))
    (cov : ⋃ v, U v = univ) (proper : ∀ v, U v ≠ univ) :
    ∃ φ : V → S d → ℝ, (∀ v, Continuous (φ v)) ∧ (∀ v x, 0 ≤ φ v x) ∧ (∀ x, ∑ v, φ v x = 1) ∧
      ∀ v x, 0 < φ v x → x ∈ U v := by
  let r (v : V) (x : S d) := infDist x (U v)ᶜ
  have pos {v x} : 0 < r v x ↔ x ∈ U v := by
    rw [← (oU v).isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr (proper v)),
      notMem_compl_iff]
  have total (x) : 0 < ∑ v, r v x := by
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cov.symm ▸ mem_univ x)
    exact Finset.sum_pos' (fun _ _ => infDist_nonneg) ⟨v, Finset.mem_univ v, pos.mpr hv⟩
  have cr (v) : Continuous (r v) := continuous_infDist_pt _
  refine ⟨fun v x => r v x / ∑ w, r w x, fun v => (cr v).div
    (continuous_finsetSum _ fun w _ => cr w) fun x => (total x).ne',
    fun v x => div_nonneg infDist_nonneg (total x).le, fun x => ?_, fun v x h => ?_⟩
  · rw [← Finset.sum_div, div_self (total x).ne']
  · exact pos.mp ((div_pos_iff_of_pos_right (total x)).mp h)

/-- For a graph without cycles of length four there is no such covering for `d ≥ 2`. -/
theorem noCovering {V : Type*} [Finite V] {G : SimpleGraph V}
    (free : ∀ a b c e, a ≠ b → c ≠ e → G.Adj a c → G.Adj c b → G.Adj b e → G.Adj e a → False)
    {d : ℕ} (hd : 2 ≤ d) :
    ¬∃ U : V → Set (S d), (∀ v, IsOpen (U v)) ∧ ⋃ v, U v = univ ∧
      ∀ v w, (∃ x, x ∈ U v ∧ -x ∈ U w) → G.Adj v w := by
  classical
  rintro ⟨U,oU,cov,adj⟩
  have := Fintype.ofFinite V
  obtain ⟨p⟩ : Nonempty (S d) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have : Nonempty V := ⟨(mem_iUnion.mp (cov.symm ▸ mem_univ p)).choose⟩
  have proper (v) : U v ≠ univ := fun h => G.loopless.irrefl v (adj v v ⟨p, by simp [h]⟩)
  obtain ⟨φ,cφ,nn,sum,inU⟩ := partition oU cov proper
  have see {v w x} (hv : 0 < φ v x) (hw : 0 < φ w (-x)) : G.Adj v w :=
    adj v w ⟨x, inU v x hv, inU w (-x) hw⟩
  have le_one (v x) : φ v x ≤ 1 := by
    rw [← sum x]; exact Finset.single_le_sum (fun w _ => nn w x) (Finset.mem_univ v)
  -- one of two opposite points sees a single vertex
  have single (x) (h : ∀ v w, 0 < φ v x → 0 < φ w x → v = w) : ∃ v, φ v x = 1 := by
    obtain ⟨v,_,hv⟩ : ∃ v ∈ Finset.univ, 0 < φ v x :=
      (Finset.sum_pos_iff_of_nonneg fun v _ => nn v x).mp (by rw [sum]; exact one_pos)
    refine ⟨v, ?_⟩
    rw [← sum x, Finset.sum_eq_single v (fun w _ hw => ?_) (by simp)]
    exact le_antisymm (not_lt.mp fun a => hw (h w v a hv)) (nn w x)
  have one (x) : (∃ v, φ v x = 1) ∨ ∃ v, φ v (-x) = 1 := by
    by_contra! no
    have a : ¬∀ v w, 0 < φ v x → 0 < φ w x → v = w := fun h =>
      (single x h).elim fun v hv => no.1 v hv
    have b : ¬∀ v w, 0 < φ v (-x) → 0 < φ w (-x) → v = w := fun h =>
      (single (-x) h).elim fun v hv => no.2 v hv
    push Not at a b
    obtain ⟨v,v',hv,hv',ne⟩ := a
    obtain ⟨w,w',hw,hw',ne'⟩ := b
    exact free v v' w w' ne ne' (see hv hw) (see hv' hw).symm (see hv' hw') (see hv hw').symm
  let a (x : S d) := Finset.univ.sup' Finset.univ_nonempty fun v => φ v x
  have ca : Continuous a := Continuous.finset_sup'_apply _ fun v _ => cφ v
  have le_a (v x) : φ v x ≤ a x := Finset.le_sup' (fun v => φ v x) (Finset.mem_univ v)
  have a_le (x) : a x ≤ 1 := Finset.sup'_le _ _ fun v _ => le_one v x
  have a_eq (x) : ∃ v, φ v x = a x := by
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun v => φ v x
    exact ⟨v,hv.symm⟩
  have a_one (x) : a x = 1 ∨ a (-x) = 1 := by
    rcases one x with ⟨v,hv⟩|⟨v,hv⟩
    · exact Or.inl (le_antisymm (a_le _) (hv.symm.le.trans (le_a v x)))
    · exact Or.inr (le_antisymm (a_le _) (hv.symm.le.trans (le_a v (-x))))
  let q (x : S d) := max 0 (2 * a x - 1)
  have cq : Continuous q := by fun_prop
  have q_pos {x} : 0 < q x ↔ 1/2 < a x := by
    simp only [q, lt_max_iff, lt_irrefl, false_or]
    constructor <;> intro h <;> linarith
  have q_nn (x) : 0 ≤ q x := le_max_left _ _
  have q_one {x} (h : a x = 1) : q x = 1 := by simp only [q, h]; norm_num
  let θ (x : S d) := Real.pi / 2 * (1 + q (-x) - q x)
  have cθ : Continuous θ := by fun_prop
  have θ_neg (x) : θ (-x) = Real.pi - θ x := by simp only [θ, neg_neg]; ring
  -- number the vertices
  let e := Fintype.equivFin V
  let up (x : S d) := ∃ v w, 1/2 < φ v x ∧ 1/2 < φ w (-x) ∧ e v < e w
  let down (x : S d) := ∃ v w, 1/2 < φ v x ∧ 1/2 < φ w (-x) ∧ e w < e v
  let ε (x : S d) : ℝ := if up x then 1 else if down x then -1 else 0
  have unique {v w x} (hv : 1/2 < φ v x) (hw : 1/2 < φ w x) : v = w := by
    by_contra ne
    have := Finset.add_le_sum (fun u _ => nn u x) (Finset.mem_univ v) (Finset.mem_univ w) ne
    rw [sum] at this
    linarith
  have ne {v w x} (hv : 1/2 < φ v x) (hw : 1/2 < φ w (-x)) : e v ≠ e w := fun h =>
    (see (by linarith) (by linarith : 0 < φ w (-x))).ne (e.injective h)
  have ε_val {v w x} (hv : 1/2 < φ v x) (hw : 1/2 < φ w (-x)) :
      ε x = if e v < e w then 1 else -1 := by
    by_cases l : e v < e w
    · have : up x := ⟨v,w,hv,hw,l⟩
      simp only [ε, l, this, ite_true]
    · have nu : ¬up x := by
        rintro ⟨v',w',hv',hw',l'⟩
        rw [unique hv' hv, unique hw' hw] at l'
        exact l l'
      have dn : down x := ⟨v,w,hv,hw,lt_of_le_of_ne (not_lt.mp l) (ne hv hw).symm⟩
      simp only [ε, l, nu, dn, ite_true, ite_false]
  have ε_abs (x) : |ε x| ≤ 1 := by
    simp only [ε]; split_ifs <;> simp
  have ε_neg (x) : ε (-x) = -ε x := by
    by_cases h : ∃ v w, 1/2 < φ v x ∧ 1/2 < φ w (-x)
    · obtain ⟨v,w,hv,hw⟩ := h
      rw [ε_val hv hw, ε_val hw (by rwa [neg_neg])]
      rcases lt_or_gt_of_ne (ne hv hw) with l|l
      · simp [l, l.not_gt]
      · simp [l, l.not_gt]
    · have n1 : ¬up x := fun ⟨v,w,hv,hw,_⟩ => h ⟨v,w,hv,hw⟩
      have n2 : ¬down x := fun ⟨v,w,hv,hw,_⟩ => h ⟨v,w,hv,hw⟩
      have n3 : ¬up (-x) := fun ⟨v,w,hv,hw,_⟩ => h ⟨w,v,by rwa [neg_neg] at hw,hv⟩
      have n4 : ¬down (-x) := fun ⟨v,w,hv,hw,_⟩ => h ⟨w,v,by rwa [neg_neg] at hw,hv⟩
      simp [ε, n1, n2, n3, n4]
  -- either the sign is defined, or the sine vanishes
  have two (x) : (∃ v w, 1/2 < φ v x ∧ 1/2 < φ w (-x)) ∨ Real.sin (θ x) = 0 := by
    by_cases h : 0 < q x ∧ 0 < q (-x)
    · obtain ⟨v,hv⟩ := a_eq x
      obtain ⟨w,hw⟩ := a_eq (-x)
      exact Or.inl ⟨v, w, hv ▸ q_pos.mp h.1, hw ▸ q_pos.mp h.2⟩
    · right
      rcases a_one x with o|o
      · have z : q (-x) = 0 := le_antisymm (not_lt.mp fun l => h ⟨by rw [q_one o]; exact one_pos, l⟩)
          (q_nn _)
        simp [θ, z, q_one o]
      · have z : q x = 0 := le_antisymm (not_lt.mp fun l => h ⟨l, by rw [q_one o]; exact one_pos⟩)
          (q_nn _)
        rw [show θ x = Real.pi by simp only [θ, z, q_one o]; ring, Real.sin_pi]
  have cont : Continuous fun x => ε x * Real.sin (θ x) := by
    have cs : Continuous fun x => Real.sin (θ x) := Real.continuous_sin.comp cθ
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rcases two x with ⟨v,w,hv,hw⟩|z
    · -- the sign is locally constant
      have near : ∀ᶠ y in 𝓝 x, ε y = ε x := by
        filter_upwards [(cφ v).continuousAt.eventually_const_lt hv,
          ((cφ w).comp continuous_neg).continuousAt.eventually_const_lt hw] with y a b
        rw [ε_val a b, ε_val hv hw]
      have c : ContinuousAt (fun y => ε x * Real.sin (θ y)) x :=
        (continuous_const.mul cs).continuousAt
      refine c.congr ?_
      filter_upwards [near] with y hy
      rw [hy]
    · have t : Tendsto (fun x => Real.sin (θ x)) (𝓝 x) (𝓝 0) := z ▸ cs.tendsto x
      change Tendsto (fun x => ε x * Real.sin (θ x)) (𝓝 x) (𝓝 (ε x * Real.sin (θ x)))
      rw [z, mul_zero]
      refine squeeze_zero_norm (fun y => ?_) (by simpa using t.abs)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (ε_abs y)
  have length (x) : Real.cos (θ x) ^ 2 + (ε x * Real.sin (θ x)) ^ 2 = 1 := by
    rcases two x with ⟨v,w,hv,hw⟩|z
    · have : ε x ^ 2 = 1 := by rw [ε_val hv hw]; split_ifs <;> norm_num
      rw [mul_pow, this, one_mul, Real.cos_sq_add_sin_sq]
    · have := Real.cos_sq_add_sin_sq (θ x)
      rw [z] at this ⊢
      simpa using this
  -- the map to the circle; for `d > 2` the other coordinates are zero
  let F (x : S d) (i : Fin d) : ℝ :=
    if i.val = 0 then Real.cos (θ x) else if i.val = 1 then ε x * Real.sin (θ x) else 0
  have cF : Continuous F := by
    refine continuous_pi fun i => ?_
    simp only [F]
    split_ifs
    · exact Real.continuous_cos.comp cθ
    · exact cont
    · exact continuous_const
  obtain ⟨x,hx⟩ := borsukUlamSphere F cF
  have h0 := congrFun hx ⟨0, by omega⟩
  have h1 := congrFun hx ⟨1, by omega⟩
  simp only [F, ite_true, one_ne_zero, ite_false, θ_neg, ε_neg, Real.cos_pi_sub,
    Real.sin_pi_sub] at h0 h1
  have z0 : Real.cos (θ x) = 0 := by linarith
  have z1 : ε x * Real.sin (θ x) = 0 := by linarith
  have := length x
  rw [z0, z1] at this
  norm_num at this

/-- A finite graph without cycles of length four that cannot be coloured with three colours. -/
lemma graph : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), ¬G.Colorable 3 ∧
    ∀ a b c e, a ≠ b → c ≠ e → G.Adj a c → G.Adj c b → G.Adj b e → G.Adj e a → False := by
  obtain ⟨V,fin,G,cycles,many⟩ := Graphs.Girth.existence (k := 3) (l := 4) le_rfl (by norm_num)
  refine ⟨V, inferInstance, G, fun h => ?_, fun a b c e ab ce h1 h2 h3 h4 => ?_⟩
  · have := ENat.toNat_le_of_le_natCast h.chromaticNumber_le
    omega
  · have inj : Function.Injective ![a,c,b,e] := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp_all [h1.ne, h2.ne, h3.ne, h4.ne, h1.ne', h2.ne', h3.ne', h4.ne', ab.symm, ce.symm]
    refine cycles 1 (by norm_num) ⟨![a,c,b,e], inj⟩ fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- comb.topological.false-sharp.witness: a graph without cycles of length at most four that
cannot be coloured with three colours refutes the claim with `d = 2`. -/
theorem witness : (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), ¬G.Colorable 3 ∧
    ¬∃ U : V → Set (S 2), (∀ v, IsOpen (U v)) ∧ ⋃ v, U v = univ ∧
      ∀ v w, (∃ x, x ∈ U v ∧ -x ∈ U w) → G.Adj v w) ∧ ¬Claim := by
  obtain ⟨V,fin,G,col,free⟩ := graph
  have no := noCovering free (d := 2) le_rfl
  exact ⟨⟨V,fin,G,col,no⟩, fun claim => no (claim V fin G 2 (by norm_num) col)⟩

end Arche.Lessons.TopologicalCombinatorics.FalseSharp
