import Mathlib
import Arche.Lessons.Singular.Chains

/-! top.singular.excision.proof, Steps 2 and 3: the subdivision `S`, the homotopy `T` and the
size of the pieces. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Subdivision
open Pairs Chains Function
universe u v w

variable {R : Type v} [CommRing R]

/-- The centre of the simplex. -/
def centre (k : ℕ) : Δ (k+1) :=
  ⟨fun _ => 1/(k+1),fun _ => by positivity,by simp; field_simp⟩

section convex
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q)

/-- The centre `b_λ` of the affine simplex with the corners `w`. -/
def bary {k : ℕ} (w : Fin (k+1) → Q) : Q := aff hQ w (centre k)

variable (R) in
/-- `S[w] = b · S∂[w]`. -/
def S : ∀ k, ((Fin k → Q) →₀ R) →ₗ[R] ((Fin k → Q) →₀ R)
  | 0 => LinearMap.id
  | k+1 => Finsupp.linearCombination R fun w =>
      cone R (bary hQ w) k (S k (td R Q k (Finsupp.single w 1)))

variable (R) in
/-- `T[w] = b · ([w] - S[w] - T∂[w])`. -/
def T : ∀ k, ((Fin k → Q) →₀ R) →ₗ[R] ((Fin (k+1) → Q) →₀ R)
  | 0 => 0
  | k+1 => Finsupp.linearCombination R fun w => cone R (bary hQ w) (k+1)
      (Finsupp.single w 1 - S R hQ (k+1) (Finsupp.single w 1) -
        T k (td R Q k (Finsupp.single w 1)))

lemma S_single {k : ℕ} (w : Fin (k+1) → Q) : S R hQ (k+1) (Finsupp.single w 1) =
    cone R (bary hQ w) k (S R hQ k (td R Q k (Finsupp.single w 1))) := by
  rw [S,Finsupp.linearCombination_single,one_smul]

lemma T_single {k : ℕ} (w : Fin (k+1) → Q) : T R hQ (k+1) (Finsupp.single w 1) =
    cone R (bary hQ w) (k+1) (Finsupp.single w 1 - S R hQ (k+1) (Finsupp.single w 1) -
        T R hQ k (td R Q k (Finsupp.single w 1))) := by
  rw [T,Finsupp.linearCombination_single,one_smul]

/-- `∂S = S∂`. -/
theorem S_bd : ∀ k (x : (Fin (k+1) → Q) →₀ R),
    td R Q k (S R hQ (k+1) x) = S R hQ k (td R Q k x) := by
  intro k
  induction k with
  | zero =>
    refine hom_ext (f := td R Q 0 ∘ₗ S R hQ 1) (g := S R hQ 0 ∘ₗ td R Q 0) fun w => ?_
    simp only [LinearMap.comp_apply]
    rw [S_single,td_cone₀]
  | succ k ih =>
    refine hom_ext (f := td R Q (k+1) ∘ₗ S R hQ (k+2)) (g := S R hQ (k+1) ∘ₗ td R Q (k+1))
      fun w => ?_
    simp only [LinearMap.comp_apply]
    rw [S_single,td_cone,ih,tdd,map_zero,map_zero,sub_zero]

/-- `∂T + T∂ = 1 - S`. -/
theorem T_bd : ∀ k (x : (Fin (k+1) → Q) →₀ R),
    td R Q (k+1) (T R hQ (k+1) x) + T R hQ k (td R Q k x) = x - S R hQ (k+1) x := by
  intro k
  -- The chain `c` in the definition of `T` is a cycle.
  suffices h : ∀ w : Fin (k+1) → Q, td R Q k (Finsupp.single w 1 -
      S R hQ (k+1) (Finsupp.single w 1) - T R hQ k (td R Q k (Finsupp.single w 1))) = 0 by
    refine hom_ext (f := td R Q (k+1) ∘ₗ T R hQ (k+1) + T R hQ k ∘ₗ td R Q k)
      (g := LinearMap.id - S R hQ (k+1)) fun w => ?_
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply]
    rw [T_single,td_cone,h,map_zero,sub_zero,sub_add_cancel]
  induction k with
  | zero => intro w; rw [map_sub,map_sub,S_bd]; simp [S,T]
  | succ k ih =>
    have ih : ∀ x : (Fin (k+1) → Q) →₀ R,
        td R Q (k+1) (T R hQ (k+1) x) + T R hQ k (td R Q k x) = x - S R hQ (k+1) x := by
      refine hom_ext (f := td R Q (k+1) ∘ₗ T R hQ (k+1) + T R hQ k ∘ₗ td R Q k)
        (g := LinearMap.id - S R hQ (k+1)) fun w => ?_
      simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply]
      rw [T_single,td_cone,ih,map_zero,sub_zero,sub_add_cancel]
    intro w
    have := ih (td R Q (k+1) (Finsupp.single w 1))
    rw [tdd,map_zero,add_zero] at this
    rw [map_sub,map_sub,S_bd,this,sub_self]

lemma T_bd₀ (x : (Fin 0 → Q) →₀ R) : td R Q 0 (T R hQ 0 x) = x - S R hQ 0 x := by simp [T,S]
end convex

/-! ### Affine maps -/
section natural
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q) {l : ℕ} (u : Fin l → Q)

variable (R) in
/-- The affine map with the corners `u`, on lists of points. -/
def tup (k : ℕ) : ((Fin k → Δ l) →₀ R) →ₗ[R] ((Fin k → Q) →₀ R) :=
  Finsupp.lmapDomain R R (fun w => aff hQ u ∘ w)

@[simp] lemma tup_single {k : ℕ} (w : Fin k → Δ l) :
    tup R hQ u k (Finsupp.single w 1) = Finsupp.single (aff hQ u ∘ w) 1 := by simp [tup]

lemma tup_td (k : ℕ) (x) : tup R hQ u k (td R _ k x) = td R _ k (tup R hQ u (k+1) x) := by
  refine hom_ext (f := tup R hQ u k ∘ₗ td R _ k) (g := td R _ k ∘ₗ tup R hQ u (k+1))
    (fun w => ?_) x
  simp only [LinearMap.comp_apply,td_single,tup_single,map_sum,map_smul,comp_assoc]

lemma tup_cone (k : ℕ) (b) (x) :
    tup R hQ u (k+1) (cone R b k x) = cone R (aff hQ u b) k (tup R hQ u k x) := by
  refine hom_ext (f := tup R hQ u (k+1) ∘ₗ cone R b k) (g := cone R _ k ∘ₗ tup R hQ u k)
    (fun w => ?_) x
  simp only [LinearMap.comp_apply,cone_single,tup_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

lemma bary_aff {k : ℕ} (w : Fin (k+1) → Δ l) :
    aff hQ u (bary (convex_splx l) w) = bary hQ (aff hQ u ∘ w) :=
  congrArg (fun f => f (centre k)) (aff_aff hQ u w)

lemma tup_S : ∀ k (x), tup R hQ u k (S R (convex_splx l) k x) = S R hQ k (tup R hQ u k x) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    refine hom_ext (f := tup R hQ u (k+1) ∘ₗ S R _ (k+1)) (g := S R hQ (k+1) ∘ₗ tup R hQ u (k+1))
      fun w => ?_
    simp only [LinearMap.comp_apply]
    rw [S_single,tup_cone,ih,tup_td,tup_single,S_single,bary_aff]

lemma tup_T : ∀ k (x),
    tup R hQ u (k+1) (T R (convex_splx l) k x) = T R hQ k (tup R hQ u k x) := by
  intro k
  induction k with
  | zero => intro x; simp [T]
  | succ k ih =>
    refine hom_ext (f := tup R hQ u (k+2) ∘ₗ T R _ (k+1)) (g := T R hQ (k+1) ∘ₗ tup R hQ u (k+1))
      fun w => ?_
    simp only [LinearMap.comp_apply]
    rw [T_single,tup_cone,map_sub (tup R hQ u (k+1)),map_sub (tup R hQ u (k+1)),ih,tup_S,tup_td,tup_single,T_single,bary_aff]

lemma psh_real (k : ℕ) (x) : psh R (aff hQ u) k (real R (convex_splx l) k x) =
    real R hQ k (tup R hQ u k x) := by
  refine hom_ext (f := psh R (aff hQ u) k ∘ₗ real R _ k) (g := real R hQ k ∘ₗ tup R hQ u k)
    (fun w => ?_) x
  simp only [LinearMap.comp_apply,real_single,psh_single,tup_single,aff_aff]
  rfl
end natural

/-! ### Singular simplices -/
section singular
variable {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

variable (R X) in
/-- `Sσ = σ_# Sι`. -/
def sS (k : ℕ) : (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ k,X) →₀ R) :=
  Finsupp.linearCombination R fun σ =>
    psh R σ k (real R (convex_splx k) k (S R (convex_splx k) k (Finsupp.single corner 1)))

variable (R X) in
/-- `Tσ = σ_# Tι`. -/
def sT (k : ℕ) : (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ (k+1),X) →₀ R) :=
  Finsupp.linearCombination R fun σ =>
    psh R σ (k+1) (real R (convex_splx k) (k+1) (T R (convex_splx k) k (Finsupp.single corner 1)))

@[simp] lemma sS_single {k : ℕ} (σ : C(Δ k,X)) : sS R X k (Finsupp.single σ 1) =
    psh R σ k (real R (convex_splx k) k (S R (convex_splx k) k (Finsupp.single corner 1))) := by
  simp [sS]
@[simp] lemma sT_single {k : ℕ} (σ : C(Δ k,X)) : sT R X k (Finsupp.single σ 1) =
    psh R σ (k+1) (real R (convex_splx k) (k+1) (T R (convex_splx k) k (Finsupp.single corner 1))) := by
  simp [sT]

lemma psh_psh (g : C(X,Y)) {Z : Type*} [TopologicalSpace Z] (f : C(Z,X)) (k : ℕ) (x) :
    psh R g k (psh R f k x) = psh R (g.comp f) k x := push_comp g f k x

/-- `S` commutes with `f_#`. -/
lemma sS_psh (f : C(X,Y)) (k : ℕ) (x) : sS R Y k (psh R f k x) = psh R f k (sS R X k x) := by
  refine hom_ext (f := sS R Y k ∘ₗ psh R f k) (g := psh R f k ∘ₗ sS R X k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,sS_single,psh_single,psh_psh]

/-- `T` commutes with `f_#`. -/
lemma sT_psh (f : C(X,Y)) (k : ℕ) (x) : sT R Y k (psh R f k x) = psh R f (k+1) (sT R X k x) := by
  refine hom_ext (f := sT R Y k ∘ₗ psh R f k) (g := psh R f (k+1) ∘ₗ sT R X k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,sT_single,psh_single,psh_psh]

section
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q)
lemma aff_comp_corner {k : ℕ} (w : Fin k → Q) : aff hQ w ∘ corner = w :=
  funext fun i => aff_corner hQ w i

/-- On affine simplices the two definitions agree. -/
lemma sS_real (k : ℕ) (x) : sS R Q k (real R hQ k x) = real R hQ k (S R hQ k x) := by
  refine hom_ext (f := sS R Q k ∘ₗ real R hQ k) (g := real R hQ k ∘ₗ S R hQ k) (fun w => ?_) x
  simp only [LinearMap.comp_apply]
  rw [real_single,sS_single,psh_real,tup_S,tup_single,aff_comp_corner]
lemma sT_real (k : ℕ) (x) : sT R Q k (real R hQ k x) = real R hQ (k+1) (T R hQ k x) := by
  refine hom_ext (f := sT R Q k ∘ₗ real R hQ k) (g := real R hQ (k+1) ∘ₗ T R hQ k) (fun w => ?_) x
  simp only [LinearMap.comp_apply]
  rw [real_single,sT_single,psh_real,tup_T,tup_single,aff_comp_corner]
end

/-- `∂S = S∂` in every space. -/
theorem sS_bd (k : ℕ) (x) : bd R X k (sS R X (k+1) x) = sS R X k (bd R X k x) := by
  refine hom_ext (f := bd R X k ∘ₗ sS R X (k+1)) (g := sS R X k ∘ₗ bd R X k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply]
  rw [single_eq σ,sS_psh,psh_bd,psh_bd,sS_psh,sS_real,real_bd,real_bd,sS_real,S_bd]

/-- `∂T + T∂ = 1 - S` in every space. -/
theorem sT_bd (k : ℕ) (x) :
    bd R X (k+1) (sT R X (k+1) x) + sT R X k (bd R X k x) = x - sS R X (k+1) x := by
  refine hom_ext (f := bd R X (k+1) ∘ₗ sT R X (k+1) + sT R X k ∘ₗ bd R X k)
    (g := LinearMap.id - sS R X (k+1)) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [single_eq σ,sS_psh,sT_psh,psh_bd,psh_bd,sT_psh,sS_real,sT_real,real_bd,real_bd,sT_real,
    ← map_add,← map_add,T_bd,map_sub,map_sub]

lemma sT_bd₀ (x) : bd R X 0 (sT R X 0 x) = x - sS R X 0 x := by
  refine hom_ext (f := bd R X 0 ∘ₗ sT R X 0) (g := LinearMap.id - sS R X 0) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [single_eq σ,sS_psh,sT_psh,psh_bd,sS_real,sT_real,real_bd,T_bd₀,map_sub,map_sub]
end singular

/-! ### Step 3: the pieces are small -/
section size
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} (hQ : Convex ℝ Q)

/-- The lists of points of the hull of `w` whose distances are at most `(k-1)/k` times those of
the corners `w`. -/
def fine {k : ℕ} (w : Fin k → Q) : Set (Fin k → Q) :=
  {u | (∀ a, (u a : E) ∈ convexHull ℝ (Set.range fun i => (w i : E))) ∧
    ∀ D : ℝ, (∀ a b, dist (w a) (w b) ≤ D) → ∀ a b, dist (u a) (u b) ≤ (k-1)/k * D}

/-- The centre is near to each corner, and so to each point of the simplex. -/
lemma near_centre {k : ℕ} (w : Fin (k+1) → Q) {D : ℝ} (h : ∀ a b, dist (w a) (w b) ≤ D)
    {x : E} (hx : x ∈ convexHull ℝ (Set.range fun i => (w i : E))) :
    dist x (bary hQ w) ≤ k/(k+1) * D := by
  refine convexHull_min ?_ (convex_closedBall (bary hQ w : E) (k/(k+1) * D)) hx
  rintro _ ⟨i,rfl⟩
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  have e : (bary hQ w : E) - w i = (1/((k:ℝ)+1)) • ∑ j, ((w j : E) - w i) := by
    have : (bary hQ w : E) = (1/((k:ℝ)+1)) • ∑ j, (w j : E) := by
      simp [bary,aff,centre,Finset.smul_sum]
    rw [this,Finset.sum_sub_distrib,smul_sub]
    congr 1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    push_cast
    rw [one_div_mul_cancel (by positivity),one_smul]
  have b : ‖∑ j, ((w j : E) - w i)‖ ≤ k * D := by
    rw [Fin.sum_univ_succAbove _ i,sub_self,zero_add]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
      (by simp : ∑ _j : Fin k, D = k * D))
    rw [← dist_eq_norm]; exact h _ _
  rw [e,norm_smul,Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1/((k:ℝ)+1) * (k * D) := by gcongr
    _ = _ := by ring

/-- The simplices in `S[w]` have corners in the simplex `w` and a diameter of at most
`n/(n+1)` times that of `w`, with `k = n+1` corners. -/
theorem S_fine : ∀ {k : ℕ} (w : Fin k → Q),
    S R hQ k (Finsupp.single w 1) ∈ Finsupp.supported R R (fine w) := by
  intro k
  induction k with
  | zero =>
    intro w
    exact Finsupp.single_mem_supported R _ ⟨fun a => a.elim0,fun _ _ a => a.elim0⟩
  | succ k ih =>
    intro w
    rw [S_single,td_single,map_sum,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul,map_smul]
    refine Submodule.smul_mem _ _ (supported_into (f := cone R (bary hQ w) k) ?_ _ (ih _))
    intro u hu
    rw [cone_single]
    refine Finsupp.single_mem_supported R _ ?_
    have inHull (a : Fin k) : (u a : E) ∈ convexHull ℝ (Set.range fun i => (w i : E)) :=
      convexHull_mono (by rintro _ ⟨j,rfl⟩; exact ⟨_,rfl⟩) (hu.1 a)
    constructor
    · refine Fin.cases ?_ (fun a => ?_)
      · refine (convex_convexHull ℝ _).sum_mem (fun i _ => (centre k).2.1 i) (centre k).2.2
          fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩
      · simpa using inHull a
    · intro D hD
      have D0 : 0 ≤ D := dist_nonneg.trans (hD 0 0)
      have c0 : (0:ℝ) ≤ k/(k+1) * D := by positivity
      push_cast
      rw [add_sub_cancel_right]
      refine Fin.cases (Fin.cases ?_ fun b => ?_) fun a => Fin.cases ?_ fun b => ?_
      · simpa using c0
      · rw [dist_comm,Subtype.dist_eq]; simpa using near_centre hQ w hD (inHull b)
      · rw [Subtype.dist_eq]; simpa using near_centre hQ w hD (inHull a)
      · simp only [Fin.cons_succ]
        have kp : (0:ℝ) < k := Nat.cast_pos.mpr a.pos
        refine (hu.2 D (fun a b => hD _ _) a b).trans ?_
        gcongr ?_ * D
        rw [div_le_div_iff₀ kp (by positivity)]
        nlinarith

/-- The iterated subdivision: the diameters go to `0`. -/
theorem S_iterate {k : ℕ} (w : Fin (k+1) → Q) {D : ℝ} (hD : ∀ a b, dist (w a) (w b) ≤ D)
    (m : ℕ) : (S R hQ (k+1))^[m] (Finsupp.single w 1) ∈ Finsupp.supported R R
      {u : Fin (k+1) → Q | ∀ a b, dist (u a) (u b) ≤ ((k:ℝ)/(k+1))^m * D} := by
  induction m with
  | zero => exact Finsupp.single_mem_supported R _ (by simpa using hD)
  | succ m ih =>
    rw [iterate_succ_apply']
    refine supported_into (f := S R hQ (k+1)) (fun u hu => ?_) _ ih
    refine Finsupp.supported_mono ?_ (S_fine hQ u)
    intro t ht a b
    refine (ht.2 _ hu a b).trans_eq ?_
    push_cast
    ring
end size
end Arche.Lessons.Singular.Subdivision
