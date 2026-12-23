import Mathlib
import Arche.Lessons.Potential.MaximumPrinciple
import Arche.Lessons.Potential.Convergence
open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.RegularPoints
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Subharmonic
  Arche.Lessons.Potential.MaximumPrinciple
variable {n : ℕ} {U : Set (E n)} {f g v w : E n → ℝ} {b : E n}

/-! ### The definitions of the atom ana.potential.regular -/

/-- `limsup f(x) ≤ M` for `x → c` in `U`. -/
def LimsupLe (U : Set (E n)) (f : E n → ℝ) (c : E n) (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 c, ∀ x ∈ U ∩ W, f x ≤ M + ε

/-- The set `S_g` of continuous subharmonic functions with border values at most `g`. -/
def Lower (U : Set (E n)) (g : E n → ℝ) : Set (E n → ℝ) :=
  {v | ContinuousOn v U ∧ Sub U (fun x => (v x : EReal)) ∧ ∀ c ∈ frontier U, LimsupLe U v c (g c)}

/-- Perron's solution. -/
def perron (U : Set (E n)) (g : E n → ℝ) (x : E n) : ℝ := sSup ((fun v => v x) '' Lower U g)

/-- Regular border points. -/
def Regular (U : Set (E n)) (b : E n) : Prop :=
  ∀ g : E n → ℝ, ContinuousOn g (frontier U) → Tendsto (perron U g) (𝓝[U] b) (𝓝 (g b))

/-- Barriers. The last condition says that the infimum over the points of `U` with distance at
least `r` from `b` is positive; it is void if there are no such points. -/
def Barrier (U : Set (E n)) (b : E n) (w : E n → ℝ) : Prop :=
  ContinuousOn w U ∧ Super U (fun x => (w x : EReal)) ∧ (∀ x ∈ U, 0 < w x) ∧
  Tendsto w (𝓝[U] b) (𝓝 0) ∧ ∀ r : ℝ, 0 < r → ∃ m : ℝ, 0 < m ∧ ∀ x ∈ U, r ≤ dist x b → m ≤ w x

/-! ### Continuous subharmonic functions -/

lemma contInt (cf : ContinuousOn f U) {x : E n} {r : ℝ} (hr : 0 < r) (s : closedBall x r ⊆ U) :
    Integrable f (nb x r) := nbIntegrable hr
  (((cf.mono s).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)

lemma subMax (cv : ContinuousOn v U) (cw : ContinuousOn w U) (hv : Sub U (fun x => (v x : EReal)))
    (hw : Sub U (fun x => (w x : EReal))) : Sub U (fun x => ((v ⊔ w) x : EReal)) := by
  have cm : ContinuousOn (v ⊔ w) U := cv.sup cw
  rw [subReal cv] at hv
  rw [subReal cw] at hw
  refine (subReal cm).mpr fun x hx => ?_
  obtain ⟨ρ,p,s,a⟩ := hv x hx
  obtain ⟨τ,q,_,c⟩ := hw x hx
  refine ⟨min ρ τ,lt_min p q,(closedBall_subset_closedBall (min_le_left _ _)).trans s,fun r hr h => ?_⟩
  have h1 := h.trans_le (min_le_left _ _)
  have t : closedBall x r ⊆ U := (closedBall_subset_closedBall h1.le).trans s
  exact sup_le ((a r hr h1).trans (integral_mono (contInt cv hr t) (contInt cm hr t)
      fun _ => le_sup_left)) ((c r hr (h.trans_le (min_le_right _ _))).trans
    (integral_mono (contInt cw hr t) (contInt cm hr t) fun _ => le_sup_right))

/-- `c + v + κ w` for `κ ≥ 0`. -/
lemma subComb (cv : ContinuousOn v U) (cw : ContinuousOn w U) (hv : Sub U (fun x => (v x : EReal)))
    (hw : Sub U (fun x => (w x : EReal))) (c : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Sub U (fun x => ((c + v x + κ * w x : ℝ) : EReal)) := by
  have cm : ContinuousOn (fun x => c + v x + κ * w x) U := by fun_prop
  rw [subReal cv] at hv
  rw [subReal cw] at hw
  refine (subReal cm).mpr fun x hx => ?_
  obtain ⟨ρ,p,s,a⟩ := hv x hx
  obtain ⟨τ,q,_,d⟩ := hw x hx
  refine ⟨min ρ τ,lt_min p q,(closedBall_subset_closedBall (min_le_left _ _)).trans s,fun r hr h => ?_⟩
  have h1 := h.trans_le (min_le_left _ _)
  have t : closedBall x r ⊆ U := (closedBall_subset_closedBall h1.le).trans s
  let _ := nbProb x hr
  have iv := contInt cv hr t
  have iw := contInt cw hr t
  have e : ∫ y, (c + v y + κ * w y) ∂nb x r = c + ∫ y, v y ∂nb x r + κ * ∫ y, w y ∂nb x r := by
    rw [integral_add (f := fun y => c + v y) ((integrable_const c).add iv) (iw.const_mul κ),
      integral_add (integrable_const c) iv,integral_const_mul]
    simp
  rw [e]
  have := mul_le_mul_of_nonneg_left (d r hr (h.trans_le (min_le_right _ _))) hκ
  linarith [a r hr h1]

lemma harmCont (h : Harm U f) : ContinuousOn f U :=
  fun x hx => (h x hx).1.continuousAt.continuousWithinAt

lemma harmSub [Nonempty (Fin n)] (op : IsOpen U) (h : Harm U f) : Sub U (fun x => (f x : EReal)) := by
  refine (subReal (harmCont h)).mpr fun x hx => ?_
  obtain ⟨ρ,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  exact ⟨ρ,p,s,fun r hr h' => (nbHarm op h hr ((closedBall_subset_closedBall h'.le).trans s)).ge⟩

lemma constSub [Nonempty (Fin n)] (op : IsOpen U) (c : ℝ) : Sub U (fun _ => (c : EReal)) :=
  harmSub (f := fun _ => c) op (Ball.harmConst c)

lemma superNeg (h : Super U (fun x => (w x : EReal))) : Sub U (fun x => ((-w x : ℝ) : EReal)) :=
  Sub.congr h fun x _ => (EReal.coe_neg (w x)).symm

lemma negSuper (h : Sub U (fun x => ((-w x : ℝ) : EReal))) : Super U (fun x => (w x : EReal)) :=
  Sub.congr h fun x _ => EReal.coe_neg (w x)

/-- Part (b) of the maximum principle for real functions. -/
lemma realMax [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hv : Sub U (fun x => (v x : EReal))) {M : ℝ} (h : ∀ c ∈ frontier U, LimsupLe U v c M) :
    ∀ x ∈ U, v x ≤ M := by
  intro x hx
  have q := partB op bd hv (M := M) (fun c hc ε pε => by
    obtain ⟨W,hW,a⟩ := h c hc ε pε
    exact ⟨W,hW,fun y hy => EReal.coe_le_coe_iff.mpr (a y hy)⟩) x hx
  exact EReal.coe_le_coe_iff.mp q

lemma LimsupLe.mono {c : E n} {M N : ℝ} (h : LimsupLe U f c M) (l : M ≤ N) : LimsupLe U f c N :=
  fun ε p => let ⟨W,hW,a⟩ := h ε p; ⟨W,hW,fun x hx => (a x hx).trans (by linarith)⟩

/-! ### Step 1 -/

lemma lowerLe [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U) {M : ℝ}
    (hM : ∀ c ∈ frontier U, g c ≤ M) (hv : v ∈ Lower U g) : ∀ x ∈ U, v x ≤ M :=
  realMax op bd hv.2.1 fun c hc => (hv.2.2 c hc).mono (hM c hc)

lemma lowerMax (hv : v ∈ Lower U g) (hw : w ∈ Lower U g) : v ⊔ w ∈ Lower U g := by
  refine ⟨hv.1.sup hw.1,subMax hv.1 hw.1 hv.2.1 hw.2.1,fun c hc ε p => ?_⟩
  obtain ⟨W,hW,a⟩ := hv.2.2 c hc ε p
  obtain ⟨V,hV,b⟩ := hw.2.2 c hc ε p
  exact ⟨W ∩ V,inter_mem hW hV,fun x hx => sup_le (a x ⟨hx.1,hx.2.1⟩) (b x ⟨hx.1,hx.2.2⟩)⟩

open Classical in
/-- `v_B`: the function `v` outside the ball and inside the harmonic function with the same values
on the sphere. -/
def replace (hn : 2 ≤ n) (a : E n) {r : ℝ} (hr : 0 < r) (v : E n → ℝ) (x : E n) : ℝ :=
  if h : ContinuousOn v (sphere a r) ∧ x ∈ ball a r then (Ball.dirichlet hn a hr h.1).choose x
  else v x

section Replace
variable {a : E n} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r)

/-- On the closed ball the new function is the solution of Dirichlet's problem. -/
lemma replaceSpec (cv : ContinuousOn v (sphere a r)) : ∃ h : E n → ℝ,
    ContinuousOn h (closedBall a r) ∧ Harm (ball a r) h ∧ EqOn h v (sphere a r) ∧
    EqOn (replace hn a hr v) h (closedBall a r) ∧ EqOn (replace hn a hr v) v (ball a r)ᶜ := by
  have q := (Ball.dirichlet hn a hr cv).choose_spec
  refine ⟨_,q.1,q.2.1,q.2.2.1,fun x hx => ?_,fun x hx => ?_⟩
  · by_cases m : x ∈ ball a r
    · simp only [replace,cv,m,and_self,dite_true]
    · have s : x ∈ sphere a r := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx)
        (not_lt.mp fun l => m (mem_ball.mpr l)))
      simp only [replace,m,and_false,dite_false]
      exact (q.2.2.1 s).symm
  · simp only [replace,show x ∉ ball a r from hx,and_false,dite_false]

include hn hr in
/-- Comparison of two harmonic functions in a ball. -/
lemma harmLe {h k : E n → ℝ} (ch : ContinuousOn h (closedBall a r)) (hh : Harm (ball a r) h)
    (ck : ContinuousOn k (closedBall a r)) (hk : Harm (ball a r) k)
    (le : ∀ x ∈ sphere a r, h x ≤ k x) : ∀ x ∈ closedBall a r, h x ≤ k x := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have q := (Maximum.elliptic (U := ball a r) (u := h - k) isOpen_ball isBounded_ball
    ⟨a,mem_ball_self hr⟩ (by rw [closure_ball _ hr.ne']; exact ch.sub ck)
    (Maximum.harmSub hh hk isOpen_ball)).1
  rw [closure_ball _ hr.ne',frontier_ball _ hr.ne'] at q
  obtain ⟨z,hz,m⟩ := q
  intro x hx
  have := m hx
  simp only [mem_ofPred_eq,Pi.sub_apply] at this
  linarith [le z hz]

lemma replaceMono (cv : ContinuousOn v (sphere a r)) (cw : ContinuousOn w (sphere a r))
    {x : E n} (le : ∀ y, y = x ∨ y ∈ sphere a r → v y ≤ w y) :
    replace hn a hr v x ≤ replace hn a hr w x := by
  obtain ⟨h,ch,hh,bh,eh,oh⟩ := replaceSpec hn hr cv
  obtain ⟨k,ck,hk,bk,ek,ok⟩ := replaceSpec hn hr cw
  by_cases m : x ∈ ball a r
  · have m' := ball_subset_closedBall m
    rw [eh m',ek m']
    exact harmLe hn hr ch hh ck hk (fun y hy => by rw [bh hy,bk hy]; exact le y (Or.inr hy)) x m'
  rw [oh m,ok m]
  exact le x (Or.inl rfl)

/-- `v ≤ v_B` and `v_B ∈ S_g`. -/
lemma replaceLower (op : IsOpen U) (s : closedBall a r ⊆ U) (hv : v ∈ Lower U g) :
    (∀ x ∈ U, v x ≤ replace hn a hr v x) ∧ replace hn a hr v ∈ Lower U g ∧
    Harm (ball a r) (replace hn a hr v) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have cs : ContinuousOn v (sphere a r) := hv.1.mono (sphere_subset_closedBall.trans s)
  obtain ⟨h,ch,hh,bh,eh,oh⟩ := replaceSpec hn hr cs
  let q := replace hn a hr v
  have le : ∀ x ∈ U, v x ≤ q x := by
    intro x hx
    by_cases m : x ∈ ball a r
    · have c := partC hv.2.1 hr s ch hh (fun y hy => (congrArg _ (bh hy).symm).le) x m
      rw [EReal.coe_le_coe_iff] at c
      exact c.trans_eq (eh (ball_subset_closedBall m)).symm
    exact (oh m).ge
  have hq : Harm (ball a r) q := Ball.harmCongr isOpen_ball hh (eh.mono ball_subset_closedBall)
  have cq : ContinuousOn q U := by
    intro x hx
    have cover : U ⊆ closedBall a r ∪ (ball a r)ᶜ ∩ U := fun y hy => by
      by_cases m : y ∈ ball a r
      · exact Or.inl (ball_subset_closedBall m)
      · exact Or.inr ⟨m,hy⟩
    by_cases m : x ∈ ball a r
    · exact (hq x m).1.continuousAt.continuousWithinAt
    refine ContinuousWithinAt.mono (continuousWithinAt_union.mpr ⟨?_,?_⟩) cover
    · by_cases m' : x ∈ closedBall a r
      · exact (ch x m').congr eh (eh m')
      · exact continuousWithinAt_of_notMem_closure (by rwa [isClosed_closedBall.closure_eq])
    · exact ((hv.1 x hx).mono inter_subset_right).congr (fun y hy => oh hy.1) (oh m)
  refine ⟨le,⟨cq,(subReal cq).mpr fun x hx => ?_,fun c hc ε p => ?_⟩,hq⟩
  · by_cases m : x ∈ ball a r
    · obtain ⟨ρ,p,t⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds m)
      exact ⟨ρ,p,t.trans (ball_subset_closedBall.trans s),fun τ hτ l =>
        (nbHarm isOpen_ball hq hτ ((closedBall_subset_closedBall l.le).trans t)).ge⟩
    obtain ⟨ρ,p,t,c⟩ := (subReal hv.1).mp hv.2.1 x hx
    refine ⟨ρ,p,t,fun τ hτ l => ?_⟩
    have t' := (closedBall_subset_closedBall (x := x) l.le).trans t
    have e : q x = v x := oh m
    rw [e]
    refine (c τ hτ l).trans (integral_mono_ae (contInt hv.1 hτ t') (contInt cq hτ t') ?_)
    exact ae_nb ((ae_restrict_mem measurableSet_ball).mono fun y hy =>
      le y (t' (ball_subset_closedBall hy)))
  obtain ⟨W,hW,z⟩ := hv.2.2 c hc ε p
  have cU : c ∉ U := by
    rw [op.frontier_eq] at hc
    exact hc.2
  refine ⟨W ∩ (closedBall a r)ᶜ,inter_mem hW (isClosed_closedBall.isOpen_compl.mem_nhds
    fun m => cU (s m)),fun x hx => ?_⟩
  have e : replace hn a hr v x = v x := oh fun m => hx.2.2 (ball_subset_closedBall m)
  rw [e]
  exact z x ⟨hx.1,hx.2.1⟩
end Replace

/-! ### Step 2 -/

lemma frontNe [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    (frontier U).Nonempty :=
  let ⟨_,hx⟩ := ne
  let ⟨p,hp,_⟩ := touch op bd hx
  ⟨p,hp⟩

/-- A constant below the border values belongs to `S_g`. -/
lemma constLower [Nonempty (Fin n)] (op : IsOpen U) {m : ℝ} (hm : ∀ c ∈ frontier U, m ≤ g c) :
    (fun _ => m) ∈ Lower U g :=
  ⟨continuousOn_const,constSub op m,fun c hc ε p =>
    ⟨univ,univ_mem,fun _ _ => by linarith [hm c hc]⟩⟩

section Perron
variable {m M : ℝ}
lemma bddLower [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hM : ∀ c ∈ frontier U, g c ≤ M) {x : E n} (hx : x ∈ U) :
    BddAbove ((fun v : E n → ℝ => v x) '' Lower U g) :=
  ⟨M,by rintro _ ⟨v,hv,rfl⟩; exact lowerLe op bd hM hv x hx⟩

lemma lePerron [Nonempty (Fin n)] (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hM : ∀ c ∈ frontier U, g c ≤ M) (hv : v ∈ Lower U g) {x : E n} (hx : x ∈ U) :
    v x ≤ perron U g x := le_csSup (bddLower op bd hM hx) ⟨v,hv,rfl⟩

lemma perronLe [Nonempty (Fin n)] (op : IsOpen U) (hm : ∀ c ∈ frontier U, m ≤ g c)
    {x : E n} {C : ℝ} (h : ∀ v ∈ Lower U g, v x ≤ C) : perron U g x ≤ C :=
  csSup_le ⟨_,_,constLower op hm,rfl⟩ (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)

lemma supsLower {V : ℕ → E n → ℝ} (h : ∀ k, V k ∈ Lower U g) (k : ℕ) :
    partialSups V k ∈ Lower U g := by
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    rw [partialSups_add_one]
    exact lowerMax ih (h _)

/-- Take the maxima of the first `k` functions and then the harmonic replacements in the ball. The
limit is harmonic in the ball, lies below `H_g`, and is equal to it where the given sequence
tends to `H_g`. -/
lemma ballLimit (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hM : ∀ c ∈ frontier U, g c ≤ M) {a : E n} {r : ℝ} (hr : 0 < r) (s : closedBall a r ⊆ U)
    {V : ℕ → E n → ℝ} (hV : ∀ k, V k ∈ Lower U g) :
    ∃ h : E n → ℝ, Harm (ball a r) h ∧
      (∀ x ∈ ball a r, Tendsto (fun k => replace hn a hr (partialSups V k) x) atTop (𝓝 (h x))) ∧
      (∀ x ∈ ball a r, h x ≤ perron U g x) ∧
      ∀ x ∈ ball a r, Tendsto (fun k => V k x) atTop (𝓝 (perron U g x)) → h x = perron U g x := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hP := supsLower hV
  have cs (k) : ContinuousOn (partialSups V k) (sphere a r) :=
    (hP k).1.mono (sphere_subset_closedBall.trans s)
  have R (k) := replaceLower hn hr op s (hP k)
  have sU : ball a r ⊆ U := ball_subset_closedBall.trans s
  have up (k) (x) (hx : x ∈ ball a r) : replace hn a hr (partialSups V k) x ≤ perron U g x :=
    lePerron op bd hM (R k).2.1 (sU hx)
  obtain ⟨h,lim,_,hh⟩ := Convergence.bounded hn isOpen_ball
    ((convex_ball a r).isConnected ⟨a,mem_ball_self hr⟩) (fun k => (R k).2.2)
    (fun k x _ => replaceMono hn hr (cs k) (cs (k+1)) fun y _ =>
      partialSups_monotone V (Nat.le_succ k) y) (mem_ball_self hr)
    ⟨perron U g a,by rintro _ ⟨k,rfl⟩; exact up k a (mem_ball_self hr)⟩
  have le (x) (hx : x ∈ ball a r) : h x ≤ perron U g x :=
    le_of_tendsto (lim x hx) (.of_forall fun k => up k x hx)
  refine ⟨h,hh,lim,le,fun x hx t => le_antisymm (le x hx) ?_⟩
  exact le_of_tendsto_of_tendsto t (lim x hx) (.of_forall fun k =>
    (le_partialSups V k x).trans ((R k).1 x (sU hx)))

/-- ana.potential.regular-points.proof, step 2: `H_g` is harmonic. -/
theorem perronHarm (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hm : ∀ c ∈ frontier U, m ≤ g c) (hM : ∀ c ∈ frontier U, g c ≤ M) : Harm U (perron U g) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  intro x₀ h₀
  obtain ⟨r,hr,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds h₀)
  have sU : ball x₀ r ⊆ U := ball_subset_closedBall.trans s
  have m₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  -- Sequences with the supremum as limit at a given point.
  have seq (x) (hx : x ∈ U) : ∃ V : ℕ → E n → ℝ, (∀ k, V k ∈ Lower U g) ∧
      Tendsto (fun k => V k x) atTop (𝓝 (perron U g x)) := by
    obtain ⟨y,_,t,hy⟩ := exists_seq_tendsto_sSup (S := (fun v : E n → ℝ => v x) '' Lower U g)
      ⟨_,_,constLower op hm,rfl⟩ (bddLower op bd hM hx)
    choose V hV e using hy
    exact ⟨V,hV,t.congr fun k => (e k).symm⟩
  obtain ⟨V,hV,tV⟩ := seq x₀ h₀
  obtain ⟨h,hh,lh,le,eq⟩ := ballLimit hn op bd hM hr s hV
  have e₀ := eq x₀ m₀ tV
  have all : EqOn (perron U g) h (ball x₀ r) := by
    intro x₁ h₁
    refine (le_antisymm (le x₁ h₁) (not_lt.mp fun lt => ?_)).symm
    obtain ⟨V',hV',tV'⟩ := seq x₁ (sU h₁)
    have hW (k) : (V ⊔ V') k ∈ Lower U g := lowerMax (hV k) (hV' k)
    obtain ⟨h',hh',lh',le',_⟩ := ballLimit hn op bd hM hr s hW
    have cs {F : ℕ → E n → ℝ} (hF : ∀ k, F k ∈ Lower U g) (k) :
        ContinuousOn (partialSups F k) (sphere x₀ r) :=
      (supsLower hF k).1.mono (sphere_subset_closedBall.trans s)
    have mono (x) (hx : x ∈ ball x₀ r) : h x ≤ h' x :=
      le_of_tendsto_of_tendsto (lh x hx) (lh' x hx) (.of_forall fun k =>
        replaceMono hn hr (cs hV k) (cs hW k) fun y _ =>
          partialSups_mono (show V ≤ V ⊔ V' from le_sup_left) k y)
    have e₁ : perron U g x₁ ≤ h' x₁ := by
      refine le_of_tendsto_of_tendsto tV' (lh' x₁ h₁) (.of_forall fun k => ?_)
      exact ((le_sup_right : V' k x₁ ≤ (V ⊔ V') k x₁).trans (le_partialSups (V ⊔ V') k x₁)).trans
        ((replaceLower hn hr op s (supsLower hW k)).1 x₁ (sU h₁))
    have z₀ : (h' - h) x₀ = 0 := sub_eq_zero.mpr
      (le_antisymm ((le' x₀ m₀).trans_eq e₀.symm) (mono x₀ m₀))
    obtain ⟨C,hC⟩ := (Harnack.harnack hn).2 (ball x₀ r) isOpen_ball
      ((convex_ball x₀ r).isConnected ⟨x₀,m₀⟩) {x₁,x₀} ((finite_singleton x₀).insert x₁).isCompact
      (insert_subset h₁ (singleton_subset_iff.mpr m₀))
    have q := hC x₁ (by simp) x₀ (by simp) (h' - h) (Maximum.harmSub hh' hh isOpen_ball)
      (fun z hz => sub_nonneg.mpr (mono z hz))
    rw [z₀,mul_zero] at q
    simp only [Pi.sub_apply] at q
    linarith
  exact Ball.harmCongr isOpen_ball hh all x₀ m₀
end Perron

/-! ### Step 3 -/

/-- ana.potential.regular-points.proof, step 3. -/
theorem barrierRegular (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hb : b ∈ frontier U) (hw : Barrier U b w) : Regular U b := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  intro g cg
  obtain ⟨cw,sw,pw,tw,iw⟩ := hw
  have sw' := superNeg sw
  have cw' : ContinuousOn (fun x => -w x) U := cw.neg
  have kf : IsCompact (frontier U) := bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨G,hG⟩ := kf.exists_bound_of_continuousOn cg
  have hG' (c) (hc : c ∈ frontier U) := abs_le.mp (hG c hc)
  have key (ε : ℝ) (pε : 0 < ε) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x ∈ U, |perron U g x - g b| ≤ ε + κ * w x := by
    obtain ⟨δ,pδ,hδ⟩ := Metric.continuousOn_iff.mp cg b hb ε pε
    obtain ⟨m,pm,hm⟩ := iw (δ/2) (half_pos pδ)
    let κ := 2*G/m
    have pG : 0 ≤ G := (norm_nonneg _).trans (hG b hb)
    have pκ : 0 ≤ κ := by unfold κ; positivity
    have κm : κ * m = 2*G := div_mul_cancel₀ _ pm.ne'
    -- Near a border point that is not close to `b` the barrier is large.
    have far (c) (hc : δ ≤ dist c b) : ∃ W ∈ 𝓝 c, ∀ x ∈ U ∩ W, 2*G ≤ κ * w x := by
      refine ⟨ball c (δ/2),ball_mem_nhds _ (half_pos pδ),fun x hx => ?_⟩
      have t := dist_triangle c x b
      have l := mem_ball.mp hx.2
      rw [dist_comm] at l
      rw [← κm]
      exact mul_le_mul_of_nonneg_left (hm x hx.1 (by linarith)) pκ
    have near (c) (hc : c ∈ frontier U) (l : dist c b < δ) := abs_lt.mp (by
      simpa [Real.dist_eq] using hδ c hc l)
    have low : (fun x => (g b - ε) + 0 + κ * -w x) ∈ Lower U g := by
      refine ⟨by fun_prop,subComb (v := fun _ => 0) continuousOn_const cw' (constSub op 0) sw' _ pκ,
        fun c hc η pη => ?_⟩
      by_cases l : dist c b < δ
      · refine ⟨univ,univ_mem,fun x hx => ?_⟩
        have := mul_nonneg pκ (pw x hx.1).le
        linarith [(near c hc l).1]
      obtain ⟨W,hW,h⟩ := far c (not_lt.mp l)
      refine ⟨W,hW,fun x hx => ?_⟩
      linarith [h x hx,(hG' c hc).1,(hG' b hb).2]
    refine ⟨κ,pκ,fun x hx => abs_le.mpr ⟨?_,?_⟩⟩
    · have := lePerron op bd (fun c hc => (hG' c hc).2) low hx
      linarith
    have up : perron U g x ≤ g b + ε + κ * w x := by
      refine perronLe op (fun c hc => (hG' c hc).1) fun v hv => ?_
      have q := realMax op bd (subComb hv.1 cw' hv.2.1 sw' 0 pκ) (M := g b + ε)
        (fun c hc η pη => ?_) x hx
      · linarith
      obtain ⟨W,hW,h⟩ := hv.2.2 c hc η pη
      by_cases l : dist c b < δ
      · refine ⟨W,hW,fun x hx => ?_⟩
        have := mul_nonneg pκ (pw x hx.1).le
        linarith [(near c hc l).2,h x hx]
      obtain ⟨W',hW',h'⟩ := far c (not_lt.mp l)
      refine ⟨W ∩ W',inter_mem hW hW',fun x hx => ?_⟩
      linarith [h x ⟨hx.1,hx.2.1⟩,h' x ⟨hx.1,hx.2.2⟩,(hG' c hc).2,(hG' b hb).1]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε pε
  obtain ⟨κ,pκ,h⟩ := key (ε/2) (half_pos pε)
  have t : Tendsto (fun x => ε/2 + κ * w x) (𝓝[U] b) (𝓝 (ε/2 + κ * 0)) :=
    (tw.const_mul κ).const_add _
  filter_upwards [t.eventually (gt_mem_nhds (show ε/2 + κ*0 < ε by linarith)),self_mem_nhdsWithin]
    with x a hx
  rw [Real.dist_eq]
  exact (h x hx).trans_lt a

/-! ### Step 4 -/

/-- The distance from `b` is subharmonic. The average of `|y-b|` is at least the average of the
component of `y-b` in the direction of `x-b`, and this one is `|x-b|`. -/
lemma distSub [Nonempty (Fin n)] (op : IsOpen U) (b : E n) :
    Sub U (fun x => ((dist x b : ℝ) : EReal)) := by
  have cd : ContinuousOn (fun x : E n => dist x b) U := by fun_prop
  refine (subReal cd).mpr fun x hx => ?_
  obtain ⟨ρ,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  refine ⟨ρ,p,s,fun r hr l => ?_⟩
  have t := (closedBall_subset_closedBall (x := x) l.le).trans s
  by_cases z : x = b
  · rw [z,dist_self]
    exact integral_nonneg fun y => dist_nonneg
  let N := ‖x - b‖
  have pN : 0 < N := norm_pos_iff.mpr (sub_ne_zero.mpr z)
  let u := N⁻¹ • (x - b)
  have nu : ‖u‖ = 1 := by simp [u,norm_smul,N,inv_mul_cancel₀ pN.ne']
  let h := fun y : E n => inner ℝ u (y - b)
  have ch : ContDiff ℝ 2 h := (innerSL ℝ u).contDiff.comp (contDiff_id.sub contDiff_const)
  have hh : Harm U h := by
    intro y _
    refine ⟨ch.contDiffAt,?_⟩
    have d (i : Fin n) : D h i = fun _ => inner ℝ u (e i) := by
      ext y
      have q := ((innerSL ℝ u).hasFDerivAt (x := y - b)).comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const b)
      change fderiv ℝ ((innerSL ℝ u) ∘ fun z => z - b) y (e i) = _
      erw [q.fderiv]
      simp
    simp_rw [d]
    simp [D]
  have hx' : h x = dist x b := by
    simp only [h,u,inner_smul_left,real_inner_self_eq_norm_sq,dist_eq_norm]
    change (N⁻¹) * N^2 = N
    field_simp
  rw [← hx',← nbHarm op hh hr t]
  refine integral_mono (contInt ch.continuous.continuousOn hr t) (contInt cd hr t) fun y => ?_
  refine (real_inner_le_norm _ _).trans_eq ?_
  rw [nu,one_mul,dist_eq_norm]

/-- ana.potential.regular-points.proof, step 4. -/
theorem regularBarrier (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hb : b ∈ frontier U) (h : Regular U b) : Barrier U b (perron U fun c => dist c b) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have cg : ContinuousOn (fun c => dist c b) (frontier U) := by fun_prop
  have kf : IsCompact (frontier U) := bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨G,hG⟩ := kf.exists_bound_of_continuousOn cg
  have hM (c) (hc : c ∈ frontier U) : dist c b ≤ G := (le_abs_self _).trans (hG c hc)
  have hh := perronHarm hn op bd (m := 0) (fun _ _ => dist_nonneg) hM
  have low : (fun x => dist x b) ∈ Lower U fun c => dist c b := by
    refine ⟨by fun_prop,distSub op b,fun c _ ε p => ⟨ball c ε,ball_mem_nhds _ p,fun x hx => ?_⟩⟩
    have := mem_ball.mp hx.2
    linarith [dist_triangle x c b]
  have ge (x) (hx : x ∈ U) : dist x b ≤ perron U (fun c => dist c b) x := lePerron op bd hM low hx
  have bU : b ∉ U := by
    rw [op.frontier_eq] at hb
    exact hb.2
  refine ⟨harmCont hh,negSuper (harmSub op (Ball.harmNeg op hh)),fun x hx => ?_,?_,fun r hr =>
    ⟨r,hr,fun x hx l => l.trans (ge x hx)⟩⟩
  · exact (dist_pos.mpr (ne_of_mem_of_not_mem hx bU)).trans_le (ge x hx)
  · simpa using h _ cg

/-- ana.potential.regular-points.proof, step 5, part (b). -/
theorem partB' (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hb : b ∈ frontier U) : Regular U b ↔ ∃ w, Barrier U b w :=
  ⟨fun h => ⟨_,regularBarrier hn op bd hb h⟩,fun ⟨_,h⟩ => barrierRegular hn op bd hb h⟩

/-! ### Step 5 -/

/-- Barriers for `U` and for the part of `U` in a ball around `b`. -/
theorem barrierLocal (hn : 2 ≤ n) (op : IsOpen U) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    (∃ w, Barrier U b w) ↔ ∃ w, Barrier (U ∩ ball b ϱ) b w := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have op' : IsOpen (U ∩ ball b ϱ) := op.inter isOpen_ball
  constructor
  · rintro ⟨w,cw,sw,pw,tw,iw⟩
    refine ⟨w,cw.mono inter_subset_left,Sub.mono sw op' inter_subset_left,fun x hx => pw x hx.1,
      tw.mono_left (nhdsWithin_mono _ inter_subset_left),fun r hr => ?_⟩
    obtain ⟨m,pm,h⟩ := iw r hr
    exact ⟨m,pm,fun x hx => h x hx.1⟩
  rintro ⟨w',cw,sw,pw,tw,iw⟩
  obtain ⟨m,pm,hm⟩ := iw (ϱ/2) (half_pos hϱ)
  let w := fun x => if x ∈ ball b ϱ then min (w' x) m else m
  -- Near each point of `U` the function is the minimum of two functions, or constant.
  have e1 : EqOn w (fun x => min (w' x) m) (U ∩ ball b ϱ) := fun x hx => ite_eq_left hx.2
  let F := U ∩ {x | ϱ/2 < dist x b}
  have oF : IsOpen F := op.inter (isOpen_lt continuous_const (by fun_prop))
  have e2 : EqOn w (fun _ => m) F := by
    intro x hx
    by_cases l : x ∈ ball b ϱ
    · exact (ite_eq_left l).trans (min_eq_right (hm x ⟨hx.1,l⟩ (le_of_lt hx.2)))
    exact ite_eq_right l
  have cover (x) (hx : x ∈ U) : x ∈ U ∩ ball b ϱ ∨ x ∈ F := by
    by_cases l : dist x b < ϱ
    · exact Or.inl ⟨hx,l⟩
    exact Or.inr ⟨hx,show ϱ/2 < dist x b by linarith [not_lt.mp l]⟩
  have c1 : ContinuousOn w (U ∩ ball b ϱ) :=
    (ContinuousOn.congr (cw.inf continuousOn_const) e1)
  have c2 : ContinuousOn w F := continuousOn_const.congr e2
  refine ⟨w,fun x hx => ?_,negSuper (Sub.of_local fun x hx => ?_),fun x hx => ?_,?_,fun r hr => ?_⟩
  · rcases cover x hx with h|h
    · exact (c1.continuousAt (op'.mem_nhds h)).continuousWithinAt
    · exact (c2.continuousAt (oF.mem_nhds h)).continuousWithinAt
  · rcases cover x hx with h|h
    · refine ⟨_,op',h,inter_subset_left,?_⟩
      refine Sub.congr (subMax cw.neg continuousOn_const (superNeg sw) (constSub op' (-m)))
        fun y hy => ?_
      have : (-w' ⊔ fun _ => -m) y = - w y := by
        rw [e1 hy]
        simp [max_neg_neg]
      exact congrArg _ this
    · refine ⟨F,oF,h,inter_subset_left,Sub.congr (constSub oF (-m)) fun y hy => ?_⟩
      rw [e2 hy]
  · rcases cover x hx with h|h
    · rw [e1 h]
      exact lt_min (pw x h) pm
    · rw [e2 h]
      exact pm
  · have eq : 𝓝[U ∩ ball b ϱ] b = 𝓝[U] b := by
      rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hϱ))]
    rw [← eq]
    have t : Tendsto (fun x => min (w' x) m) (𝓝[U ∩ ball b ϱ] b) (𝓝 (min 0 m)) :=
      tw.min tendsto_const_nhds
    rw [min_eq_left pm.le] at t
    exact t.congr' (Eventually.mono self_mem_nhdsWithin fun x hx => (e1 hx).symm)
  · obtain ⟨m',pm',h'⟩ := iw r hr
    refine ⟨min m' m,lt_min pm' pm,fun x hx l => ?_⟩
    rcases cover x hx with h|h
    · rw [e1 h]
      exact min_le_min_right _ (h' x h l)
    · rw [e2 h]
      exact min_le_right _ _

/-- ana.potential.regular-points.proof, step 5, part (c). -/
theorem partC' (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U) (hb : b ∈ frontier U)
    {ϱ : ℝ} (hϱ : 0 < ϱ) : Regular U b ↔ Regular (U ∩ ball b ϱ) b := by
  have op' : IsOpen (U ∩ ball b ϱ) := op.inter isOpen_ball
  have hb' : b ∈ frontier (U ∩ ball b ϱ) := by
    rw [op.frontier_eq] at hb
    rw [op'.frontier_eq]
    refine ⟨mem_closure_iff_nhds.mpr fun t ht => ?_,fun h => hb.2 h.1⟩
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hb.1 _ (inter_mem ht (ball_mem_nhds b hϱ))
    exact ⟨z,hz.1,hz',hz.2⟩
  rw [partB' hn op bd hb,partB' hn op' (bd.subset inter_subset_left) hb',barrierLocal hn op hϱ]

open Classical in
/-- `H_g` and `g` together. -/
def glued (U : Set (E n)) (g : E n → ℝ) (x : E n) : ℝ := if x ∈ U then perron U g x else g x

/-- ana.potential.regular-points.proof. The four parts. In (d) the function `glued U g` is `H_g` in
`U` and `g` on the border; it solves Dirichlet's problem. -/
theorem regularPoints (hn : 2 ≤ n) (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    (∀ g, ContinuousOn g (frontier U) → Harm U (perron U g) ∧
      ∃ p ∈ frontier U, ∃ q ∈ frontier U, IsMinOn g (frontier U) p ∧ IsMaxOn g (frontier U) q ∧
        ∀ x ∈ U, g p ≤ perron U g x ∧ perron U g x ≤ g q) ∧
    (∀ b ∈ frontier U, Regular U b ↔ ∃ w, Barrier U b w) ∧
    (∀ b ∈ frontier U, ∀ ϱ : ℝ, 0 < ϱ → (Regular U b ↔ Regular (U ∩ ball b ϱ) b)) ∧
    ((∀ b ∈ frontier U, Regular U b) → ∀ g, ContinuousOn g (frontier U) →
      ContinuousOn (glued U g) (closure U) ∧ EqOn (glued U g) (perron U g) U ∧
      Harm U (glued U g) ∧ EqOn (glued U g) g (frontier U)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have kf : IsCompact (frontier U) := bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have nf := frontNe op bd ne
  have A (g) (cg : ContinuousOn g (frontier U)) : Harm U (perron U g) ∧
      ∃ p ∈ frontier U, ∃ q ∈ frontier U, IsMinOn g (frontier U) p ∧ IsMaxOn g (frontier U) q ∧
        ∀ x ∈ U, g p ≤ perron U g x ∧ perron U g x ≤ g q := by
    obtain ⟨p,hp,mp⟩ := kf.exists_isMinOn nf cg
    obtain ⟨q,hq,mq⟩ := kf.exists_isMaxOn nf cg
    have l : ∀ c ∈ frontier U, g p ≤ g c := fun c hc => mp hc
    have u : ∀ c ∈ frontier U, g c ≤ g q := fun c hc => mq hc
    exact ⟨perronHarm hn op bd l u,p,hp,q,hq,mp,mq,fun x hx =>
      ⟨lePerron op bd u (constLower op l) hx,perronLe op l fun v hv => lowerLe op bd u hv x hx⟩⟩
  refine ⟨A,fun b hb => partB' hn op bd hb,fun b hb ϱ hϱ => partC' hn op bd hb hϱ,fun reg g cg => ?_⟩
  have e1 : EqOn (glued U g) (perron U g) U := fun x hx => ite_eq_left hx
  have e2 : EqOn (glued U g) g (frontier U) := fun x hx => ite_eq_right (by
    rw [op.frontier_eq] at hx
    exact hx.2)
  have hh := Ball.harmCongr op (A g cg).1 e1
  refine ⟨fun x hx => ?_,e1,hh,e2⟩
  by_cases m : x ∈ U
  · exact (hh x m).1.continuousAt.continuousWithinAt
  have fx : x ∈ frontier U := by
    rw [op.frontier_eq]
    exact ⟨hx,m⟩
  rw [closure_eq_self_union_frontier]
  refine continuousWithinAt_union.mpr ⟨?_,(cg x fx).congr e2 (e2 fx)⟩
  unfold ContinuousWithinAt
  rw [e2 fx]
  exact (reg x fx g cg).congr' (Eventually.mono self_mem_nhdsWithin fun y hy => (e1 hy).symm)

end Arche.Lessons.Potential.RegularPoints
