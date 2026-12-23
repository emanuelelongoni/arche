import Mathlib
namespace Arche.Lessons.Optimisation.Conjugate
open Set Polynomial.Chebyshev
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Module.End ℝ E} {b a : E} {x r p : ℕ → E} {k : ℕ} {m L : ℝ}

def K (A : Module.End ℝ E) (b : E) (k : ℕ) :=
  Submodule.span ℝ ((fun i : ℕ => (A^i) b) '' Iio k)

lemma inc {j : ℕ} (h : j ≤ k) : K A b j ≤ K A b k :=
  Submodule.span_mono (Set.image_mono (Iio_subset_Iio h))

lemma shift {v : E} (h : v ∈ K A b k) : A v ∈ K A b (k+1) := by
  refine Submodule.span_induction (p := fun v _ => A v ∈ K A b (k+1)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i+1,Nat.succ_lt_succ hi,by simp [pow_succ']⟩
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c v _ hv; rw [map_smul]; exact Submodule.smul_mem _ _ hv

lemma first (A : Module.End ℝ E) (b : E) (k : ℕ) : b ∈ K A b (k+1) :=
  Submodule.subset_span ⟨0,Nat.zero_lt_succ _,by simp⟩

lemma splitK {v : E} (hv : v ∈ K A b (k+1)) :
    ∃ c : ℝ, v + c • ((A^k) b) ∈ K A b k := by
  unfold K at *
  rw [show Iio (k+1) = insert k (Iio k) by ext; simp, image_insert_eq] at hv
  exact Submodule.mem_span_insert'.mp hv

lemma extend {v u : E} (hv : v ∈ K A b (k+1)) (hn : v ∉ K A b k)
    (hu : u ∈ K A b (k+1)) : ∃ c : ℝ, u+c • v ∈ K A b k := by
  obtain ⟨s,hs⟩ := splitK hv
  obtain ⟨t,ht⟩ := splitK hu
  have ne : s ≠ 0 := by rintro rfl; simp [hn] at hs
  refine ⟨-t/s,?_⟩
  have e := (K A b k).add_mem ht ((K A b k).smul_mem (-t/s) hs)
  rw [smul_add,smul_smul,div_mul_cancel₀ _ ne,neg_smul] at e
  convert e using 1
  abel

structure Run (A : Module.End ℝ E) (b : E) (x r p : ℕ → E) : Prop where
  init : x 0 = 0 ∧ r 0 = b ∧ p 0 = b
  next : ∀ i, r i ≠ 0 →
    let α := ‖r i‖^2 / ⟪p i,A (p i)⟫
    x (i+1) = x i + α • p i ∧ r (i+1) = r i - α • A (p i) ∧
    p (i+1) = r (i+1) + (‖r (i+1)‖^2/‖r i‖^2) • p i

structure Inv (A : Module.End ℝ E) (b : E) (x r p : ℕ → E) (i : ℕ) : Prop where
  mem : x i ∈ K A b i
  res : r i = b - A (x i)
  diff : p i-r i ∈ K A b i
  orth : ∀ v ∈ K A b i, ⟪r i,v⟫ = 0
  conj : ∀ v ∈ K A b i, ⟪p i,A v⟫ = 0

lemma Inv.rm (h : Inv A b x r p k) : r k ∈ K A b (k+1) := by
  rw [h.res]; exact Submodule.sub_mem _ (first _ _ _) (shift h.mem)

lemma invariant (sym : A.IsSymmetric) (pos : ∀ v ≠ 0, 0 < ⟪v,A v⟫)
    (run : Run A b x r p) (live : ∀ i < k, r i ≠ 0) : Inv A b x r p k := by
  induction k with
  | zero =>
    obtain ⟨u,v,w⟩ := run.init
    constructor <;> simp [K,u,v,w]
  | succ i ih =>
    have h := ih (fun j hj => live j (by omega))
    have nz := live i (by omega)
    have rr := pow_pos (norm_pos_iff.mpr nz) 2
    have rp : ⟪r i,p i⟫ = ‖r i‖^2 := by
      have e := h.orth _ h.diff
      rw [inner_sub_right,real_inner_self_eq_norm_sq] at e
      linarith
    have out : p i ∉ K A b i := fun hi => by linarith [h.orth _ hi]
    have pp := pos (p i) (fun e => out (e ▸ (K A b i).zero_mem))
    have pin : p i ∈ K A b (i+1) := by
      simpa using (K A b (i+1)).add_mem (inc (Nat.le_succ i) h.diff) h.rm
    let α := ‖r i‖^2 / ⟪p i,A (p i)⟫
    obtain ⟨xs,rs,ps⟩ := run.next i nz
    have old (v) (hv : v ∈ K A b i) : ⟪r (i+1),v⟫ = 0 := by
      rw [rs,inner_sub_left,real_inner_smul_left,sym,h.orth v hv,h.conj v hv,mul_zero,sub_zero]
    have lastP : ⟪r (i+1),p i⟫ = 0 := by
      rw [rs,inner_sub_left,real_inner_smul_left,rp,real_inner_comm (p i),div_mul_cancel₀ _ pp.ne',sub_self]
    have orth (v) (hv : v ∈ K A b (i+1)) : ⟪r (i+1),v⟫ = 0 := by
      obtain ⟨c,hc⟩ := extend pin out hv
      simpa [inner_add_right,real_inner_smul_right,lastP] using old _ hc
    have oldA (v) (hv : v ∈ K A b i) : ⟪p (i+1),A v⟫ = 0 := by
      rw [ps,inner_add_left,real_inner_smul_left,orth _ (shift hv),h.conj v hv,mul_zero,add_zero]
    have lastA : ⟪p (i+1),A (p i)⟫ = 0 := by
      have eq : α • A (p i) = r i-r (i+1) := by rw [rs,sub_sub_cancel]
      have z := congrArg (fun v => ⟪r (i+1),v⟫) eq
      rw [real_inner_smul_right,inner_sub_right,orth _ h.rm,real_inner_self_eq_norm_sq] at z
      rw [ps,inner_add_left,real_inner_smul_left]
      unfold α at z
      field_simp at z ⊢
      linarith
    refine ⟨?_,?_,?_,orth,?_⟩
    · rw [xs]; exact Submodule.add_mem _ (inc (Nat.le_succ i) h.mem) (Submodule.smul_mem _ _ pin)
    · rw [rs,xs,map_add,map_smul,h.res]; abel
    · rw [ps,add_sub_cancel_left]; exact Submodule.smul_mem _ _ pin
    · intro v hv
      obtain ⟨c,hc⟩ := extend pin out hv
      simpa [map_add,map_smul,inner_add_right,real_inner_smul_right,lastA] using oldA _ hc


variable [FiniteDimensional ℝ E]
def spectrumIn (A : Module.End ℝ E) (m L : ℝ) :=
  ∀ t : ℝ, Module.End.HasEigenvalue A t → m ≤ t ∧ t ≤ L

abbrev basis (s : A.IsSymmetric) := s.eigenvectorBasis (n := Module.finrank ℝ E) rfl
abbrev ev (s : A.IsSymmetric) := s.eigenvalues (n := Module.finrank ℝ E) rfl

lemma diag (s : A.IsSymmetric) (v : E) :
    ⟪v,A v⟫ = ∑ i, ev s i * ((basis s).repr v i)^2 := by
  rw [← (basis s).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm ((basis s) i) v, ← OrthonormalBasis.repr_apply_apply,
    ← OrthonormalBasis.repr_apply_apply]
  simp only [basis,s.eigenvectorBasis_apply_self_apply,ev,RCLike.ofReal_real_eq_id, id_eq]
  ring

lemma positive (s : A.IsSymmetric) (sp : spectrumIn A m L) (hm : 0 < m)
    (v : E) (hv : v ≠ 0) : 0 < ⟪v,A v⟫ := by
  have p := mul_pos hm (pow_pos (norm_pos_iff.mpr hv) 2)
  apply p.trans_le
  rw [← (basis s).repr.norm_map v, EuclideanSpace.norm_sq_eq, Finset.mul_sum,diag s]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (sp _ (s.hasEigenvalue_eigenvalues rfl i)).1 (sq_nonneg _)

def obj (A : Module.End ℝ E) (b v : E) := ⟪v,A v⟫/2 - ⟪b,v⟫
def anorm (A : Module.End ℝ E) (v : E) := Real.sqrt ⟪v,A v⟫

omit [FiniteDimensional ℝ E] in
lemma expand (s : A.IsSymmetric) (b u v : E) :
    obj A b v-obj A b u = ⟪v-u,A (v-u)⟫/2 - ⟪b-A u,v-u⟫ := by
  simp only [obj,map_sub,inner_sub_left,inner_sub_right]
  rw [s u u,← s u v,real_inner_comm v (A u)]
  ring

/-- ana.optimisation.conjugate.proof, the objective gap and its minimum. -/
theorem objective (s : A.IsSymmetric) (sp : spectrumIn A m L) (hm : 0 < m)
    (sol : A a = b) (v : E) :
    obj A b a ≤ obj A b v ∧ obj A b v-obj A b a = (anorm A (v-a))^2/2 := by
  have e := expand s b a v
  rw [sol,sub_self,inner_zero_left,sub_zero] at e
  have nn : 0 ≤ ⟪v-a,A (v-a)⟫ := by
    by_cases h : v-a = 0
    · simp [h]
    exact (positive s sp hm _ h).le
  rw [anorm,Real.sq_sqrt nn]
  exact ⟨by linarith,e⟩

/-- ana.optimisation.conjugate.proof (a), nearest Krylov iterate. -/
theorem best (s : A.IsSymmetric) (sp : spectrumIn A m L) (hm : 0 < m)
    (run : Run A b x r p) (live : ∀ i < k, r i ≠ 0) :
    x k ∈ K A b k ∧ ∀ v ∈ K A b k, obj A b (x k) ≤ obj A b v := by
  have h := invariant s (positive s sp hm) run live
  refine ⟨h.mem,fun v hv => ?_⟩
  have e := expand s b (x k) v
  rw [← h.res,h.orth _ (Submodule.sub_mem _ hv h.mem)] at e
  by_cases z : v = x k
  · simp [z]
  linarith [positive s sp hm _ (sub_ne_zero.mpr z)]

/-- ana.optimisation.conjugate.proof (a), at most n nonzero orthogonal residuals. -/
theorem stops (s : A.IsSymmetric) (sp : spectrumIn A m L) (hm : 0 < m)
    (sol : A a = b) (run : Run A b x r p) :
    ∃ k ≤ Module.finrank ℝ E, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a := by
  let n := Module.finrank ℝ E
  have pos := positive s sp hm
  have hit : ∃ k ≤ n, r k = 0 := by
    by_contra! h
    have inv (i : Fin (n+1)) := invariant s pos run (k := i) (fun j hj => h j (by omega))
    have pair (i j : Fin (n+1)) (hij : i.val < j.val) : ⟪r j,r i⟫ = 0 :=
      (inv j).orth _ (inc (show i.val+1 ≤ j.val from hij) (inv i).rm)
    have li := linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
      (v := fun i : Fin (n+1) => r i) (fun i => h i (by omega)) (by
        intro i j ne
        rcases lt_or_gt_of_ne ne with u|u
        · rw [real_inner_comm]; exact pair i j u
        exact pair j i u)
    have bad : n+1 ≤ n := by simpa [n] using li.fintype_card_le_finrank
    omega
  classical
  obtain ⟨hk,hz⟩ := Nat.find_spec hit
  have live : ∀ i < Nat.find hit, r i ≠ 0 :=
    fun i hi e => Nat.find_min hit hi ⟨by omega,e⟩
  refine ⟨_,hk,live,hz,?_⟩
  have eq := (invariant s pos run live).res
  rw [hz,← sol] at eq
  by_contra ne
  have bad := pos _ (sub_ne_zero.mpr ne)
  rw [map_sub,← sub_eq_zero.mp eq.symm,sub_self,inner_zero_right] at bad
  exact bad.false


def cheb (k : ℕ) (u : ℝ) := (T ℝ k).eval u

lemma recT (k : ℕ) (u : ℝ) : cheb (k+2) u = 2*u*cheb (k+1) u - cheb k u := by
  simp [cheb,T_add_two]

-- Evaluate the polynomial by recurrence. The vector is T_k(t) a - T_k(t-cA) a.
lemma candidate (s : A.IsSymmetric) (sol : A a = b) (t c : ℝ) (k : ℕ) :
    ∃ y ∈ K A b k, ∀ i, (basis s).repr y i =
      (cheb k t-cheb k (t-c*ev s i))*(basis s).repr a i := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0,Submodule.zero_mem _,fun i => by simp [cheb]⟩
  | one =>
    refine ⟨c • b,Submodule.smul_mem _ _ (first A b 0),fun i => ?_⟩
    rw [← sol]
    simp [basis,ev,cheb,s.eigenvectorBasis_apply_self_apply]
    ring
  | more j h₀ h₁ =>
    obtain ⟨y,hy,ey⟩ := h₀
    obtain ⟨z,hz,ez⟩ := h₁
    refine ⟨(2*t) • z + (2*c) • (cheb (j+1) t • b - A z) - y,?_,fun i => ?_⟩
    · exact Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (inc (Nat.le_succ _) hz))
        (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.smul_mem _ _ (first _ _ _)) (shift hz)))) (inc (by omega) hy)
    · have act (v : E) : (basis s).repr (A v) i = ev s i * (basis s).repr v i :=
        s.eigenvectorBasis_apply_self_apply rfl v i
      rw [← sol]
      simp only [map_sub,map_add,map_smul,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
        smul_eq_mul,act,ey,ez,recT]
      ring

lemma outside (d : ℝ) (hd : 0 < d) (k : ℕ) :
    cheb k ((d+1/d)/2) = (d^k+1/d^k)/2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more j h₀ h₁ =>
    rw [recT,h₀,h₁,pow_succ,pow_succ]
    field_simp
    ring

def ratio (L m : ℝ) := (Real.sqrt L - Real.sqrt m)/(Real.sqrt L + Real.sqrt m)

lemma denominator (hm : 0 < m) (hl : m < L) (k : ℕ) :
    0 < ratio L m ∧ 1 ≤ 2*ratio L m^k * cheb k ((L+m)/(L-m)) := by
  have hL : 0 < L := hm.trans hl
  have h := Real.sqrt_lt_sqrt hm.le hl
  have hp := sub_pos.mpr h
  have hd : 0 < ratio L m := div_pos hp (by positivity)
  have he : (L+m)/(L-m) = (ratio L m+1/ratio L m)/2 := by
    have e : L-m = (Real.sqrt L-Real.sqrt m)*(Real.sqrt L+Real.sqrt m) := by
      nlinarith [Real.sq_sqrt hm.le,Real.sq_sqrt hL.le]
    rw [e]
    unfold ratio
    field_simp
    nlinarith [Real.sq_sqrt hm.le,Real.sq_sqrt hL.le]
  refine ⟨hd,?_⟩
  rw [he,outside _ hd]
  have z : ratio L m^k * (1/ratio L m^k) = 1 := mul_one_div_cancel (by positivity)
  nlinarith [sq_nonneg (ratio L m^k)]

lemma numerator (hl : m < L) (k : ℕ) {u : ℝ} (hu : m ≤ u ∧ u ≤ L) :
    |cheb k ((L+m)/(L-m)-2/(L-m)*u)| ≤ 1 := by
  let t := (L+m)/(L-m)-2/(L-m)*u
  have b : -1 ≤ t ∧ t ≤ 1 := by
    have h := sub_pos.mpr hl
    unfold t
    constructor <;> field_simp <;> linarith
  change |(T ℝ k).eval t| ≤ 1
  rw [← Real.cos_arccos b.1 b.2,T_real_cos]
  exact Real.abs_cos_le_one _


/-- ana.optimisation.conjugate.proof (b), compare to the normalized Chebyshev polynomial. -/
theorem rate (s : A.IsSymmetric) (sp : spectrumIn A m L) (hm : 0 < m) (hl : m < L)
    (sol : A a = b) (run : Run A b x r p) (live : ∀ i < k, r i ≠ 0) :
    anorm A (x k-a) ≤ 2*ratio L m^k * anorm A a := by
  let t := (L+m)/(L-m)
  let c := 2/(L-m)
  let D := cheb k t
  let C := 2*ratio L m^k
  obtain ⟨hd,hD⟩ := denominator hm hl k
  change 1 ≤ C*D at hD
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := pos_of_mul_pos_right (by linarith : 0 < C*D) cp.le
  obtain ⟨y,hy,ey⟩ := candidate s sol t c k
  let v := D⁻¹ • y
  have nearest : anorm A (x k-a) ≤ anorm A (v-a) := by
    have cmp := (best s sp hm run live).2 v (Submodule.smul_mem _ _ hy)
    have nn : 0 ≤ anorm A (v-a) := Real.sqrt_nonneg _
    nlinarith [(objective s sp hm sol (x k)).2,(objective s sp hm sol v).2]
  apply nearest.trans
  have est : ⟪v-a,A (v-a)⟫ ≤ C^2*⟪a,A a⟫ := by
    rw [diag s,diag s,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : m ≤ ev s i ∧ ev s i ≤ L := sp _ (s.hasEigenvalue_eigenvalues rfl i)
    have small : |cheb k (t-c*ev s i) / D| ≤ C := by
      rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
      exact (numerator hl k hi).trans hD
    have coord : (basis s).repr (v-a) i =
        -(cheb k (t-c*ev s i) / D) * (basis s).repr a i := by
      simp only [v,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,ey]
      change D⁻¹ * ((D-_) * _) - _ = _
      field_simp
      ring
    rw [coord,mul_pow,neg_sq,mul_left_comm (C^2)]
    apply mul_le_mul_of_nonneg_left _ (hm.le.trans hi.1)
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) small 2)
      (sq_nonneg _)
  change anorm A (v-a) ≤ C * anorm A a
  unfold anorm
  rw [← Real.sqrt_sq cp.le, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt est

/-- ana.optimisation.conjugate.proof, all conclusions. -/
theorem conjugate (s : A.IsSymmetric) (sp : spectrumIn A m L) (hm : 0 < m)
    (hl : m < L) (sol : A a = b) :
    (∀ v, obj A b a ≤ obj A b v ∧ obj A b v-obj A b a = (anorm A (v-a))^2/2) ∧
    ∀ x r p, Run A b x r p →
      (∀ k, (∀ i < k, r i ≠ 0) →
        x k ∈ K A b k ∧ (∀ v ∈ K A b k, obj A b (x k) ≤ obj A b v) ∧
        anorm A (x k-a) ≤ 2*ratio L m^k * anorm A a) ∧
      ∃ k ≤ Module.finrank ℝ E, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a := by
  refine ⟨objective s sp hm sol,fun x r p run => ⟨?_,stops s sp hm sol run⟩⟩
  intro k live
  exact ⟨(best s sp hm run live).1,(best s sp hm run live).2,rate s sp hm hl sol run live⟩

end
end Arche.Lessons.Optimisation.Conjugate
