import Mathlib
import Arche.Lessons.Singular.Sums
import Arche.Lessons.Singular.Excision
import Arche.Lessons.Cells.Skeleton

/-! The homology of `(X^n, X^(n-1))` for a CW complex: top.cells.homology.proof, Step 1. The space
`X^n` is `C.sk (n+1)`. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.CellPairs
open Pairs Chains Sums Function Topology Set
open Arche.Lessons.Cells.Complex (CW D D_le)
open Arche.Lessons.Singular.Homotopy (mapRel_comp)
local notation "I" => unitInterval
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (C : CW.{0,0} X) (n : ℕ)

/-! ### Pushing the ball to its border -/
/-- The factor `1 / max(|z|, 1/(1+t))`. -/
def den {n : ℕ} (t : I) (z : D n) : ℝ := max ‖z.1‖ (1+(t:ℝ))⁻¹
lemma den_pos {n : ℕ} (t : I) (z : D n) : 0 < den t z :=
  lt_max_of_lt_right (inv_pos.mpr (by linarith [t.2.1]))
lemma den_le {n : ℕ} (t : I) (z : D n) : den t z ≤ 1 :=
  max_le (D_le z) (inv_le_one_of_one_le₀ (by linarith [t.2.1]))
/-- Move the points of the ball along the rays from the centre; the time `1` sends the points with
`|z| ≥ 1/2` to the border. -/
def st {n : ℕ} (t : I) (z : D n) : D n := ⟨(den t z)⁻¹ • z.1,by
  rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg (den_pos t z).le,
    inv_mul_le_one₀ (den_pos t z)]
  exact le_max_left _ _⟩
lemma norm_st {n : ℕ} (t : I) (z : D n) : ‖(st t z).1‖ = (den t z)⁻¹ * ‖z.1‖ := by
  change ‖(den t z)⁻¹ • z.1‖ = _
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (den_pos t z).le]
lemma continuous_st {n : ℕ} : Continuous fun p : I × D n => st p.1 p.2 := by
  have : Continuous fun p : I × D n => den p.1 p.2 := by
    exact Continuous.max (by fun_prop) (Continuous.inv₀ (f := fun p : I × D n => 1 + (p.1:ℝ))
      (by fun_prop) fun p => (by linarith [p.1.2.1] : (0:ℝ) < 1 + (p.1:ℝ)).ne')
  exact Continuous.subtype_mk ((this.inv₀ fun p => (den_pos _ _).ne').smul (by fun_prop)) _
lemma st_border {n : ℕ} (t : I) (z : D n) (h : ‖z.1‖ = 1) : st t z = z := by
  have : den t z = 1 := le_antisymm (den_le t z) (h ▸ le_max_left _ _)
  apply Subtype.ext
  change (den t z)⁻¹ • z.1 = z.1
  rw [this,inv_one,one_smul]
lemma st_zero {n : ℕ} (z : D n) : st 0 z = z := by
  have : den 0 z = 1 := le_antisymm (den_le _ z) (le_max_of_le_right (by simp))
  apply Subtype.ext
  change (den 0 z)⁻¹ • z.1 = z.1
  rw [this,inv_one,one_smul]
lemma st_grow {n : ℕ} (t : I) (z : D n) : ‖z.1‖ ≤ ‖(st t z).1‖ := by
  rw [norm_st]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ (den_pos t z)).mpr (den_le t z))
lemma st_one {n : ℕ} (z : D n) (h : 1/2 ≤ ‖z.1‖) : ‖(st 1 z).1‖ = 1 := by
  have : den 1 z = ‖z.1‖ := max_eq_left (by norm_num; linarith)
  rw [norm_st,this,inv_mul_cancel₀ (by linarith)]

attribute [irreducible] den st
lemma cont_time {n : ℕ} (z : D n) : Continuous fun t : I => st t z := by
  have h : Continuous fun t : I => (t,z) := by fun_prop
  exact continuous_st.comp h
lemma cont_ball {n : ℕ} (t : I) : Continuous fun z : D n => st t z := by
  have h : Continuous fun z : D n => (t,z) := by fun_prop
  exact continuous_st.comp h
lemma cont_swap {n : ℕ} : Continuous fun p : D n × I => st p.2 p.1 := by
  have h : Continuous fun p : D n × I => (p.2,p.1) := by fun_prop
  exact continuous_st.comp h

/-- The border and the outer half of the ball. -/
abbrev bor (n : ℕ) : Set (D n) := {z | ‖z.1‖ = 1}
abbrev outer (n : ℕ) : Set (D n) := {z | 1/2 ≤ ‖z.1‖}
lemma bor_outer (n : ℕ) : bor n ⊆ outer n := fun z (h : ‖z.1‖ = 1) => by
  change 1/2 ≤ ‖z.1‖; rw [h]; norm_num

/-- The deformation of the ball. -/
def ballH (n : ℕ) : (ContinuousMap.id (D n)).Homotopy
    ⟨fun z => st 1 z,cont_ball 1⟩ where
  toFun := fun p => st p.1 p.2
  continuous_toFun := continuous_st
  map_zero_left := st_zero
  map_one_left := fun _ => rfl
lemma ballH_apply {n : ℕ} (t : I) (z : D n) : (ballH n).symm (t,z) = st (unitInterval.symm t) z := by
  rw [ContinuousMap.Homotopy.symm_apply]; rfl
lemma ball_collapse (k : ℕ) : Bijective (mapRel R (ContinuousMap.id (D n)) (A := bor n)
    (B := outer n) (bor_outer n) k) := by
  refine collapse (bor_outer n) (ballH n).symm (fun t z hz => ?_) (fun t z hz => ?_)
    (fun z hz => st_one z hz) k
  · rw [ballH_apply,st_border _ z hz]; exact hz
  · rw [ballH_apply]; exact le_trans hz (st_grow _ z)

/-! ### The skeleton -/
/-- The space `X^n`. -/
abbrev W := ↥(C.sk (n+1))
/-- The characteristic map into `X^n`. -/
def ch (e : C.Cell n) : C(D n,W C n) := ⟨fun z => ⟨C.Φ e z,C.Φ_sk e z⟩,by fun_prop⟩
/-- `X^(n-1)` in `X^n`. -/
abbrev low : Set (W C n) := {x | x.1 ∈ C.sk n}
/-- `X^(n-1)` with the outer halves of the cells of dimension `n`. -/
abbrev near : Set (W C n) := {x | x.1 ∈ C.sk n ∨ 1/2 ≤ ‖(C.coord x.1).1‖}

lemma mem_low (x : W C n) : x ∈ low C n ↔ (C.cell x.1).1 < n := C.mem_sk
lemma points (x : W C n) : x ∈ low C n ∨ ∃ e z, ‖z.1‖ < 1 ∧ ch C n e z = x := by
  obtain ⟨_,⟨m,e⟩,hm,z,hz,rfl⟩ := x
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h|h
  · exact .inl ⟨⟨m,e⟩,h,z,hz,rfl⟩
  · obtain rfl : m = n := h
    exact .inr ⟨e,z,hz,rfl⟩
lemma ch_low (e : C.Cell n) (z : D n) : ch C n e z ∈ low C n ↔ ‖z.1‖ = 1 := by
  refine ⟨fun h => ?_,fun h => C.border_sk e z h⟩
  by_contra q
  have := (mem_low C n _).mp h
  change (C.cell (C.Φ e z)).1 < n at this
  rw [C.cell_eq e z (lt_of_le_of_ne (D_le z) q)] at this
  exact lt_irrefl _ this
lemma ch_near (e : C.Cell n) (z : D n) : ch C n e z ∈ near C n ↔ z ∈ outer n := by
  rcases (D_le z).lt_or_eq with h|h
  · have p := congrArg (fun p : (Σ c : (Σ n, C.Cell n), D c.1) => ‖p.2.1‖) (C.pos_eq e z h)
    change ‖(C.coord (C.Φ e z)).1‖ = ‖z.1‖ at p
    change _ ∨ 1/2 ≤ ‖(C.coord (C.Φ e z)).1‖ ↔ 1/2 ≤ ‖z.1‖
    rw [p]
    exact or_iff_right fun q => h.ne ((ch_low C n e z).mp q)
  · exact ⟨fun _ => bor_outer n h,fun _ => .inl ((ch_low C n e z).mpr h)⟩
lemma low_near : low C n ⊆ near C n := fun _ h => .inl h

/-- Closed sets in `X^n`. -/
lemma closed_W {A : Set (W C n)} (h₁ : ∀ m, m < n → ∀ e : C.Cell m, IsClosed {z : D m |
    ∃ h : C.Φ e z ∈ C.sk (n+1), (⟨_,h⟩ : W C n) ∈ A})
    (h₂ : ∀ e, IsClosed (ch C n e ⁻¹' A)) : IsClosed A := by
  have : IsClosed (Subtype.val '' A) := by
    refine C.closed_attach (n+1) _ (by rintro _ ⟨x,_,rfl⟩; exact x.2) fun m hm e => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h|h
    · convert h₁ m h e using 1
      ext z
      exact ⟨fun ⟨x,hx,q⟩ => ⟨q ▸ x.2,by convert hx; exact q.symm⟩,fun ⟨q,hx⟩ => ⟨_,hx,rfl⟩⟩
    · obtain rfl : m = n := h
      convert h₂ e using 1
      ext z
      exact ⟨fun ⟨x,hx,q⟩ => by
        have : ch C m e z = x := Subtype.ext q.symm
        rwa [mem_preimage,this],fun hx => ⟨_,hx,rfl⟩⟩
  convert this.preimage continuous_subtypeVal using 1
  exact (preimage_image_eq A Subtype.val_injective).symm

open Classical in
/-- The deformation on `X^n`. -/
def mv (x : W C n) (t : I) : W C n := if h : x ∈ low C n then x else
  ⟨C.Φ (C.cell x.1).2 (st t (C.coord x.1)),C.sk_mono (C.mem_sk.mp x.2) (C.Φ_sk _ _)⟩
lemma mv_low {x : W C n} (h : x ∈ low C n) (t : I) : mv C n x t = x := dite_eq_left h
lemma mv_ch (e : C.Cell n) (z : D n) (t : I) : mv C n (ch C n e z) t = ch C n e (st t z) := by
  rcases (D_le z).lt_or_eq with h|h
  · rw [mv,dite_eq_right (fun q => h.ne ((ch_low C n e z).mp q))]
    apply Subtype.ext
    exact congrArg (fun p : (Σ c : (Σ n, C.Cell n), D c.1) => C.Φ p.1.2 (st t p.2)) (C.pos_eq e z h)
  · rw [mv_low C n ((ch_low C n e z).mpr h),st_border t z h]
lemma continuous_mv : Continuous fun p : W C n × I => mv C n p.1 p.2 := by
  have cont (x) : Continuous (mv C n x) := by
    rcases points C n x with h|⟨e,z,_,rfl⟩
    · exact continuous_const.congr fun t => (mv_low C n h t).symm
    · exact ((ch C n e).continuous.comp (cont_time z)).congr
        fun t => (mv_ch C n e z t).symm
  let f : W C n → C(I,W C n) := fun x => ⟨mv C n x,cont x⟩
  have hf : Continuous f := by
    refine continuous_iff_isClosed.mpr fun V hV => closed_W C n (fun m hm e => ?_) fun e => ?_
    · have up (z : D m) : C.Φ e z ∈ C.sk (n+1) := C.sk_mono (by omega) (C.Φ_sk e z)
      let g : D m → C(I,W C n) := fun z => ContinuousMap.const I ⟨C.Φ e z,up z⟩
      have hg : Continuous g := ContinuousMap.continuous_const'.comp
        (Continuous.subtype_mk (C.Φ e).continuous up)
      have q (z : D m) : f ⟨C.Φ e z,up z⟩ = g z :=
        ContinuousMap.ext fun t => mv_low C n (C.sk_mono hm (C.Φ_sk e z)) t
      have : {z : D m | ∃ h : C.Φ e z ∈ C.sk (n+1), (⟨_,h⟩ : W C n) ∈ f ⁻¹' V} = g ⁻¹' V := by
        ext z
        constructor
        · rintro ⟨h,hx⟩; change g z ∈ V; rw [← q]; exact hx
        · intro hx; refine ⟨up z,?_⟩; change f _ ∈ V; rw [q]; exact hx
      rw [this]; exact hV.preimage hg
    · let G : C(D n × I,W C n) := ⟨fun p => ch C n e (st p.2 p.1),
        (ch C n e).continuous.comp cont_swap⟩
      have q (z : D n) : f (ch C n e z) = G.curry z :=
        ContinuousMap.ext fun t => mv_ch C n e z t
      have : ch C n e ⁻¹' (f ⁻¹' V) = G.curry ⁻¹' V := by
        ext z; change f (ch C n e z) ∈ V ↔ G.curry z ∈ V; rw [q]
      rw [this]; exact hV.preimage G.curry.continuous
  exact (ContinuousMap.uncurry ⟨f,hf⟩).continuous

/-- The deformation as a homotopy. -/
def spaceH : (ContinuousMap.id (W C n)).Homotopy ⟨fun x => mv C n x 1,
    (continuous_mv C n).comp (by fun_prop : Continuous fun x : W C n => (x,(1:I)))⟩ where
  toFun := fun p => mv C n p.2 p.1
  continuous_toFun := (continuous_mv C n).comp (by fun_prop : Continuous fun p : I × W C n => (p.2,p.1))
  map_zero_left := fun x => by
    rcases points C n x with h|⟨e,z,_,rfl⟩
    · exact mv_low C n h 0
    · exact (mv_ch C n e z 0).trans (congrArg _ (st_zero z))
  map_one_left := fun _ => rfl
lemma spaceH_apply (t : I) (x : W C n) :
    (spaceH C n).symm (t,x) = mv C n x (unitInterval.symm t) := by
  rw [ContinuousMap.Homotopy.symm_apply]; rfl

lemma space_collapse (k : ℕ) : Bijective (mapRel R (ContinuousMap.id (W C n)) (A := low C n)
    (B := near C n) (low_near C n) k) := by
  refine collapse (low_near C n) (spaceH C n).symm (fun t x hx => ?_) (fun t x hx => ?_)
    (fun x hx => ?_) k
  · rw [spaceH_apply,mv_low C n hx]; exact hx
  · rw [spaceH_apply]
    rcases points C n x with h|⟨e,z,_,rfl⟩
    · rw [mv_low C n h]; exact hx
    · rw [mv_ch,ch_near]; exact le_trans ((ch_near C n e z).mp hx) (st_grow _ z)
  · change mv C n x 1 ∈ low C n
    rcases points C n x with h|⟨e,z,_,rfl⟩
    · rw [mv_low C n h]; exact h
    · rw [mv_ch,ch_low]; exact st_one z ((ch_near C n e z).mp hx)

/-! ### The open cells -/
lemma closed_low : IsClosed (low C n) := (C.closed_sk n).preimage continuous_subtypeVal
/-- The open ball. -/
abbrev Bo (n : ℕ) := ↥((bor n)ᶜ : Set (D n))
lemma Bo_lt {n : ℕ} (z : Bo n) : ‖z.1.1‖ < 1 := lt_of_le_of_ne (D_le z.1) z.2
/-- An open cell in the union of the open cells. -/
def op (e : C.Cell n) : C(Bo n,↥(low C n)ᶜ) :=
  ⟨fun z => ⟨ch C n e z.1,fun h => z.2 ((ch_low C n e z.1).mp h)⟩,by fun_prop⟩
lemma op_inj {e e' : C.Cell n} {z z' : Bo n} (h : op C n e z = op C n e' z') : e = e' ∧ z = z' := by
  have q : C.Φ e z.1 = C.Φ e' z'.1 := congrArg (fun x : ↥(low C n)ᶜ => x.1.1) h
  have := C.inj ⟨n,e⟩ ⟨n,e'⟩ z.1 z'.1 (Bo_lt z) (Bo_lt z') q
  simp only [Sigma.mk.injEq] at this
  obtain ⟨⟨_,h₁⟩,h₂⟩ := this
  obtain rfl := eq_of_heq h₁
  exact ⟨rfl,Subtype.ext (eq_of_heq h₂)⟩
lemma op_emb (e : C.Cell n) : IsOpenEmbedding (op C n e) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (op C n e).continuous
    (fun z z' h => (op_inj C n h).2) fun O hO => ?_
  -- The complement of the image is closed in `X^n`.
  obtain ⟨O',hO',rfl⟩ := isOpen_induced_iff.mp hO
  let A : Set (W C n) := {x | ¬ ∃ z : D n, z ∈ O' ∧ ‖z.1‖ < 1 ∧ ch C n e z = x}
  have hA : IsClosed A := by
    refine closed_W C n (fun m hm e' => ?_) fun e' => ?_
    · have : {z : D m | ∃ h : C.Φ e' z ∈ C.sk (n+1), (⟨_,h⟩ : W C n) ∈ A} = univ := ?_
      · rw [this]; exact isClosed_univ
      refine eq_univ_of_forall fun z => ⟨C.sk_mono (by omega) (C.Φ_sk e' z),?_⟩
      rintro ⟨w,_,hw,q⟩
      refine hw.ne ((ch_low C n e w).mp ?_)
      rw [q]; exact C.sk_mono hm (C.Φ_sk e' z)
    · by_cases h : e' = e
      · subst h
        have : ch C n e' ⁻¹' A = (O' ∩ {z | ‖z.1‖ < 1})ᶜ := by
          ext z
          refine not_congr ⟨?_,fun g => ⟨z,g.1,g.2,rfl⟩⟩
          rintro ⟨w,h₁,h₂,q⟩
          have hz : ‖z.1‖ < 1 := lt_of_le_of_ne (D_le z) fun g =>
            h₂.ne ((ch_low C n e' w).mp (q ▸ (ch_low C n e' z).mpr g))
          have := (op_inj C n (z := ⟨w,h₂.ne⟩) (z' := ⟨z,hz.ne⟩) (Subtype.ext q)).2
          have : w = z := congrArg Subtype.val this
          exact this ▸ ⟨h₁,h₂⟩
        rw [this]
        exact (hO'.inter (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
      · convert isClosed_univ
        refine eq_univ_of_forall fun z => ?_
        rintro ⟨w,_,hw,q⟩
        have hz : ‖z.1‖ < 1 := lt_of_le_of_ne (D_le z) fun g =>
          hw.ne ((ch_low C n e w).mp (q ▸ (ch_low C n e' z).mpr g))
        exact h (op_inj C n (z := ⟨w,hw.ne⟩) (z' := ⟨z,hz.ne⟩) (Subtype.ext q)).1.symm
  convert hA.isOpen_compl.preimage continuous_subtypeVal using 1
  ext x
  simp only [mem_image,mem_preimage,mem_compl_iff,A,mem_ofPred_eq,not_not]
  exact ⟨fun ⟨z,hz,q⟩ => ⟨z.1,hz,Bo_lt z,congrArg Subtype.val q⟩,
    fun ⟨z,h₁,h₂,q⟩ => ⟨⟨z,h₂.ne⟩,h₁,Subtype.ext q⟩⟩

variable (R) in
/-- `Φ_*` on the homology of the pairs. -/
abbrev chs (e : C.Cell n) (k : ℕ) : HRel R (D n) (bor n) k →ₗ[R] HRel R (W C n) (low C n) k :=
  mapRel R (ch C n e) (fun z hz => (ch_low C n e z).mpr hz) k

/-- Step 1: the homology of `(X^n,X^(n-1))` is the direct sum over the cells of dimension `n` of the
homology of `(D^n,S^(n-1))`. -/
theorem partA (k : ℕ) : Bijective (Finsupp.lsum ℕ (R := R) fun e => chs R C n e k) := by
  classical
  -- The union of the open cells, without the inner halves.
  have s := sum_bij (R := R) (op C n) (op_emb C n) (fun x => by
      rcases points C n x.1 with h|⟨e,z,hz,h⟩
      · exact absurd h x.2
      · exact ⟨e,⟨z,hz.ne⟩,Subtype.ext h⟩) (fun e e' z z' h => (op_inj C n h).1)
    (N := val (low C n)ᶜ ⁻¹' near C n) (M := val (bor n)ᶜ ⁻¹' outer n) (fun e z => ch_near C n e z.1) k
  have x₁ := Small.partC (R := R) (Z := low C n) (A := near C n) (by
    rw [(closed_low C n).closure_eq]
    have : IsClosed {x : W C n | ¬ (x ∈ low C n ∨ 1/2 < ‖(C.coord x.1).1‖)} := by
      refine closed_W C n (fun m hm e => ?_) fun e => ?_
      · have : {z : D m | ∃ h : C.Φ e z ∈ C.sk (n+1), (⟨_,h⟩ : W C n) ∈ {x : W C n |
            ¬ (x ∈ low C n ∨ 1/2 < ‖(C.coord x.1).1‖)}} = ∅ :=
          eq_empty_of_forall_notMem fun z ⟨_,q⟩ => q (.inl (C.sk_mono hm (C.Φ_sk e z)))
        rw [this]; exact isClosed_empty
      · convert isClosed_le (f := fun z : D n => ‖z.1‖) (g := fun _ => (1/2 : ℝ)) (by fun_prop) continuous_const using 1
        ext z
        rw [mem_preimage,mem_ofPred_eq,not_or,ch_low,not_lt]
        rcases (D_le z).lt_or_eq with h|h
        · have p := congrArg (fun p : (Σ c : (Σ n, C.Cell n), D c.1) => ‖p.2.1‖) (C.pos_eq e z h)
          change ‖(C.coord (C.Φ e z)).1‖ = ‖z.1‖ at p
          change _ ∧ ‖(C.coord (C.Φ e z)).1‖ ≤ 1/2 ↔ ‖z.1‖ ≤ 1/2
          rw [p]; exact and_iff_right h.ne
        · exact ⟨fun q => absurd h q.1,fun q => by
            change ‖z.1‖ ≤ 1/2 at q; rw [h] at q; norm_num at q⟩
    refine fun x hx => mem_interior.mpr ⟨_,?_,this.isOpen_compl,not_not.mpr (.inl hx)⟩
    exact fun y hy => (not_not.mp hy).imp id le_of_lt) k
  have x₂ := Small.partC (R := R) (Z := bor n) (A := outer n) (by
    have : IsClosed (bor n) := isClosed_eq (by fun_prop) continuous_const
    rw [this.closure_eq]
    refine fun z hz => mem_interior.mpr ⟨{z | 1/2 < ‖z.1‖},fun w (hw : 1/2 < ‖w.1‖) => (hw.le : 1/2 ≤ ‖w.1‖),
      isOpen_lt continuous_const (by fun_prop),?_⟩
    change 1/2 < ‖z.1‖
    rw [show ‖z.1‖ = 1 from hz]; norm_num) k
  have y₁ := space_collapse (R := R) C n k
  have y₂ := ball_collapse (R := R) n k
  -- The two squares.
  let a := LinearEquiv.ofBijective _ x₂
  let b := LinearEquiv.ofBijective _ y₂
  let u := (b.trans a.symm)
  let v := (LinearEquiv.ofBijective _ y₁).trans (LinearEquiv.ofBijective _ x₁).symm
  have sq (e : C.Cell n) (x : HRel R (D n) (bor n) k) : v (chs R C n e k x) =
      mapRel R (op C n e) (fun z hz => (ch_near C n e z.1).mpr hz) k (u x) := by
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq]
    have h : a (u x) = b x := a.apply_symm_apply _
    have h₁ := mapRel_comp (R := R) (ch C n e) (val (bor n)ᶜ) (A := val (bor n)ᶜ ⁻¹' outer n)
      (B := outer n) (C := near C n) (fun z hz => (ch_near C n e z).mpr hz) (fun _ h => h) k (u x)
    have h₂ := mapRel_comp (R := R) (ch C n e) (ContinuousMap.id (D n)) (A := bor n)
      (B := outer n) (C := near C n) (fun z hz => (ch_near C n e z).mpr hz) (bor_outer n) k x
    have h₃ := mapRel_comp (R := R) (val (low C n)ᶜ) (op C n e) (A := val (bor n)ᶜ ⁻¹' outer n)
      (B := val (low C n)ᶜ ⁻¹' near C n) (C := near C n) (fun _ h => h)
      (fun z hz => (ch_near C n e z.1).mpr hz) k (u x)
    have h₄ := mapRel_comp (R := R) (ContinuousMap.id (W C n)) (ch C n e) (A := bor n)
      (B := low C n) (C := near C n) (low_near C n) (fun z hz => (ch_low C n e z).mpr hz) k x
    refine h₄.trans (Eq.trans ?_ h₃.symm)
    refine Eq.trans h₂.symm (Eq.trans ?_ h₁)
    exact congrArg _ h.symm
  have key : v.toLinearMap ∘ₗ Finsupp.lsum ℕ (R := R) (fun e => chs R C n e k) =
      Finsupp.lsum ℕ (R := R) (fun e => mapRel R (op C n e)
        (fun z hz => (ch_near C n e z.1).mpr hz) k) ∘ₗ
        (Finsupp.mapRange.linearEquiv (α := C.Cell n) u).toLinearMap := by
    refine Finsupp.lhom_ext fun e x => ?_
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Finsupp.mapRange.linearEquiv_apply,
      Finsupp.lsum_single,Finsupp.mapRange_single]
    exact sq e x
  have := s.comp (Finsupp.mapRange.linearEquiv (α := C.Cell n) u).bijective
  refine (Bijective.of_comp_iff' v.bijective _).mp ?_
  convert this using 1
  exact congrArg DFunLike.coe key
end Arche.Lessons.Singular.CellPairs
