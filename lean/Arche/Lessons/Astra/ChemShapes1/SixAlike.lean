import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ChemShapes1.SixAlike
open Matrix
abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev I := Fin 6
abbrev Perm := Equiv.Perm I

-- Index 0 represents place 1. Reflecting the odd-indexed horizontal
-- coordinates through the origin puts them underneath the other triangle.
def sign (prism : Bool) : ℝ := if prism then -1 else 1
def pts (b : Bool) (r t : ℝ) : I → V :=
  let s := Real.sqrt 3 * r / 2
  let a := sign b
  ![![r,0,t], ![a*r/2,a*s,-t], ![-r/2,s,t],
    ![-a*r,0,-t], ![-r/2,-s,t], ![a*r/2,-a*s,-t]]

def moves (P : I → V) (σ : Perm) (A : M) (u : V) : Prop :=
  Aᵀ * A = 1 ∧ ∀ i, A *ᵥ P i + u = P (σ i)
def actions (P : I → V) (proper : Bool) : Set Perm :=
  {σ | ∃ A u, moves P σ A u ∧ (proper = true → A.det = 1)}

def shift (k : I) : Perm := Equiv.addLeft k
def flip (k : I) : Perm := (Equiv.neg I).trans (shift k)
def ringGroup : Set Perm := Set.range shift ∪ Set.range flip
def half : Set Perm := shift '' {k | k.val % 2 = 0} ∪ flip '' {k | k.val % 2 = 1}
def adj (i j : I) := j = i+1 ∨ j = i-1
def dist2 (x y : V) := (x-y) ⬝ᵥ (x-y)

lemma keep {P : I → V} {σ : Perm} {A : M} {u : V} (h : moves P σ A u) (i j : I) :
    dist2 (P (σ i)) (P (σ j)) = dist2 (P i) (P j) := by
  unfold dist2
  rw [← h.2,← h.2,add_sub_add_right_eq_sub,← mulVec_sub,← vecMul_transpose A,
    ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,h.1,one_mulVec]

-- For the prism, a step is a -120 degree rotation and mid-plane reflection.
-- At height zero, choose both generators to have positive determinant.
def step (b : Bool) (t : ℝ) : M :=
  let a := sign b
  !![a/2, -a*Real.sqrt 3/2, 0; a*Real.sqrt 3/2, a/2, 0; 0,0,if t = 0 then 1 else -1]
def mirror (t : ℝ) : M := !![1,0,0;0,-1,0;0,0,if t = 0 then -1 else 1]

set_option maxHeartbeats 1500000 in
lemma step_ok (b : Bool) (r t : ℝ) :
    moves (pts b r t) (shift 1) (step b t) 0 ∧
    (step b t).det = (if t = 0 then 1 else -1) := by
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_,?_⟩,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three] <;>
      cases b <;> by_cases h : t = 0 <;> norm_num [sign,h] <;> ring_nf <;> rw [sq] <;> ring
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp (config := { decide := true }) [step,pts,shift] <;>
      cases b <;> by_cases h : t = 0 <;> norm_num [sign,h] <;> ring_nf <;> rw [sq] <;> ring
  · cases b <;> by_cases h : t = 0 <;> norm_num [step,det_fin_three,sign,h] <;>
      ring_nf <;> rw [sq] <;> ring

lemma mirror_ok (b : Bool) (r t : ℝ) :
    moves (pts b r t) (flip 0) (mirror t) 0 ∧
    (mirror t).det = (if t = 0 then 1 else -1) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> by_cases h : t = 0 <;>
      norm_num [mirror,Matrix.mul_apply,Fin.sum_univ_three,one_apply,h]
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;> by_cases h : t = 0 <;>
      simp (config := { decide := true }) [mirror,pts,flip,shift,h]
  · by_cases h : t = 0 <;> norm_num [mirror,det_fin_three,h]

lemma compose {P : I → V} {σ τ : Perm} {A B : M}
    (h : moves P σ A 0) (k : moves P τ B 0) :
    moves P (σ * τ) (A * B) 0 := by
  refine ⟨by rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,h.1,one_mul,k.1],?_⟩
  intro i
  rw [← mulVec_mulVec,← show P (τ i) = B *ᵥ P i by simpa using (k.2 i).symm]
  exact h.2 _

lemma allSteps (b : Bool) (r t : ℝ) (k : I) :
    moves (pts b r t) (shift k) (step b t ^ k.val) 0 := by
  induction k using Fin.induction with
  | zero => simp [moves,shift]
  | succ i ih =>
    have e : shift i.succ = shift 1 * shift i.castSucc := by clear ih; revert i; decide
    rw [e,Fin.val_succ,pow_succ']
    exact compose (step_ok b r t).1 ih

lemma allFlips (b : Bool) (r t : ℝ) (k : I) :
    moves (pts b r t) (flip k) (step b t ^ k.val * mirror t) 0 := by
  rw [show flip k = shift k * flip 0 by revert k; decide]
  exact compose (allSteps b r t k) (mirror_ok b r t).1

lemma neighbor {b : Bool} {r t : ℝ} (hr : 0 < r) (ht : b → 0 < t)
    (hn : b = false → 2*t^2 ≠ r^2) (i j : I) :
    dist2 (pts b r t i) (pts b r t j) = (if b then 3*r^2 else r^2) + 4*t^2 ↔ adj i j := by
  have red (k : I) :
      dist2 (pts b r t 0) (pts b r t k) = (if b then 3*r^2 else r^2) + 4*t^2 ↔ adj 0 k := by
    generalize hs : Real.sqrt 3 * r / 2 = s
    have e : 4*s^2 = 3*r^2 := by rw [← hs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
    have a := sq_pos_of_pos hr
    have d := sq_nonneg t
    unfold pts
    rw [hs]
    cases b <;> simp at ht hn
    · fin_cases k <;> simp (config := {decide := true}) [dist2,dotProduct,Fin.sum_univ_three,sign,adj] <;>
        first | linarith | (intro q; apply hn; linarith)
    · have w := sq_pos_of_pos ht
      fin_cases k <;> simp (config := {decide := true}) [dist2,dotProduct,Fin.sum_univ_three,sign,adj] <;> linarith
  have h := keep (allSteps b r t i) 0 (j-i)
  simp [shift] at h
  rw [h,red]
  unfold adj
  rw [zero_add,zero_sub,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm (1:I),add_comm (-1:I),sub_eq_add_neg]

lemma ring_unique {σ τ : Perm} (a : ∀ i j, adj i j → adj (σ i) (σ j))
    (d : ∀ i j, adj i j → adj (τ i) (τ j)) (h : σ 0 = τ 0) (e : σ 1 = τ 1) : σ = τ := by
  have advance (i j k : I) (x : adj i j) (y : adj j k) (z : i ≠ k)
      (u : σ i = τ i) (v : σ j = τ j) : σ k = τ k := by
    have p := a i j x
    have q := a j k y
    have r := d j k y
    rw [u,v] at p
    rw [v] at q
    have n := σ.injective.ne z
    rw [u] at n
    have m := τ.injective.ne z
    unfold adj at *
    grind
  have w := advance 0 1 2 (by left; rfl) (by left; rfl) (by decide) h e
  have x := advance 1 2 3 (by left; rfl) (by left; rfl) (by decide) e w
  have y := advance 2 3 4 (by left; rfl) (by left; rfl) (by decide) w x
  have z := advance 3 4 5 (by left; rfl) (by left; rfl) (by decide) x y
  ext i : 1
  fin_cases i <;> first | exact h | exact e | exact w | exact x | exact y | exact z

lemma upper {b : Bool} {r t : ℝ} (hr : 0 < r) (ht : b → 0 < t)
    (hn : b = false → 2*t^2 ≠ r^2) {σ : Perm} {A : M} {u : V}
    (hm : moves (pts b r t) σ A u) : σ ∈ ringGroup := by
  have a (i j) (h : adj i j) : adj (σ i) (σ j) := by
    rw [← neighbor hr ht hn, keep hm]
    exact (neighbor hr ht hn _ _).mpr h
  rcases a 0 1 (by left; rfl) with h|h
  · have d : ∀ k i j, adj i j → adj (shift k i) (shift k j) := by unfold adj; decide
    exact .inl ⟨σ 0, (ring_unique a (d _) (by simp [shift]) h).symm⟩
  · have d : ∀ k i j, adj i j → adj (flip k i) (flip k j) := by unfold adj; decide
    exact .inr ⟨σ 0, (ring_unique a (d _) (by simp [flip,shift]) (by simpa [flip,shift,sub_eq_add_neg] using h)).symm⟩

def basis (b : Bool) (r t : ℝ) : M := Matrix.of (fun i j => pts b r t ⟨j.val,by omega⟩ i)
lemma unique {b : Bool} {r t : ℝ} (hr : 0 < r) (ht : t ≠ 0)
    {σ : Perm} {A B : M} {u : V} (h : moves (pts b r t) σ A u)
    (e : moves (pts b r t) σ B 0) : A = B := by
  have z : ∑ i, pts b r t i = 0 := by
    ext i; fin_cases i <;> simp [pts,Fin.sum_univ_succ]; ring
  have m := Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) (g := fun i => pts b r t (σ i))
    (fun i _ => h.2 i)
  rw [Finset.sum_add_distrib,← mulVec_sum, z, mulVec_zero,zero_add,Equiv.sum_comp,z,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at m
  have u0 := (smul_eq_zero.mp m).resolve_left (by norm_num)
  subst u
  have p : A * basis b r t = B * basis b r t := by
    ext i j
    exact congrFun (add_right_cancel ((h.2 ⟨j.val,by omega⟩).trans (e.2 ⟨j.val,by omega⟩).symm)) i
  have det : (basis b r t).det ≠ 0 := by
    have f : (basis b r t).det = ((if b then -1 else 3) * r * (Real.sqrt 3 * r / 2) * t) := by
      cases b <;> norm_num [basis,det_fin_three,pts,sign] <;> ring
    rw [f]; cases b <;> norm_num [hr.ne',ht]
  simpa only [Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),mul_one]
    using congrArg (· * (basis b r t)⁻¹) p

lemma classify {b : Bool} {r t : ℝ} (hr : 0 < r) (ht : b → 0 < t)
    (hn : b = false → 2*t^2 ≠ r^2) (proper : Bool) :
    actions (pts b r t) proper = if proper ∧ t ≠ 0 then half else ringGroup := by
  have ps (k : I) (h : t ≠ 0) : (step b t ^ k.val).det = 1 ↔ k.val % 2 = 0 := by
    rw [det_pow,(step_ok b r t).2,ite_eq_right h]
    fin_cases k <;> norm_num
  have pf (k : I) (h : t ≠ 0) :
      (step b t ^ k.val * mirror t).det = 1 ↔ k.val % 2 = 1 := by
    rw [det_mul,det_pow,(step_ok b r t).2,(mirror_ok b r t).2,ite_eq_right h]
    fin_cases k <;> norm_num
  ext σ
  constructor
  · rintro ⟨A,u,m,d⟩
    have q := upper hr ht hn m
    split_ifs with h
    · rcases q with ⟨k,rfl⟩|⟨k,rfl⟩
      · rw [unique hr h.2 m (allSteps b r t k)] at d
        exact .inl ⟨k,(ps k h.2).mp (d h.1),rfl⟩
      · rw [unique hr h.2 m (allFlips b r t k)] at d
        exact .inr ⟨k,(pf k h.2).mp (d h.1),rfl⟩
    exact q
  · split_ifs with h
    · rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
      · exact ⟨_,_,allSteps b r t k,fun _ => (ps k h.2).mpr hk⟩
      · exact ⟨_,_,allFlips b r t k,fun _ => (pf k h.2).mpr hk⟩
    · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
      · refine ⟨_,_,allSteps b r t k,fun q => ?_⟩
        rw [det_pow,(step_ok b r t).2,ite_eq_left (not_ne_iff.mp (fun n => h ⟨q,n⟩)),one_pow]
      · refine ⟨_,_,allFlips b r t k,fun q => ?_⟩
        rw [det_mul,det_pow,(step_ok b r t).2,(mirror_ok b r t).2,
          ite_eq_left (not_ne_iff.mp (fun n => h ⟨q,n⟩)),one_pow,one_mul]

lemma size : ringGroup.ncard = 12 ∧ half.ncard = 6 := by
  have hs : Function.Injective shift := by unfold Function.Injective; decide
  have hf : Function.Injective flip := by unfold Function.Injective; decide
  have neq : ∀ a b, shift a ≠ flip b := by decide
  have dis : Disjoint (Set.range shift) (Set.range flip) :=
    Set.disjoint_left.mpr (by rintro _ ⟨a,rfl⟩ ⟨b,e⟩; exact neq a b e.symm)
  constructor
  · rw [ringGroup,Set.ncard_union_eq dis,Set.ncard_range_of_injective hs,Set.ncard_range_of_injective hf]
    simp [I]
  · have de := dis.mono (Set.image_subset_range shift {k | k.val % 2 = 0})
      (Set.image_subset_range flip {k | k.val % 2 = 1})
    rw [half,Set.ncard_union_eq de,Set.ncard_image_of_injective _ hs,Set.ncard_image_of_injective _ hf,
      ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    decide

-- At the omitted height the three antipodal pairs lie on equal
-- perpendicular radii and even a single pair can be interchanged.
def Octahedron (P : I → V) : Prop :=
  (∀ i : I, P (i+3) = -P i) ∧ ∃ s : ℝ, 0 < s ∧
    ∀ i j : Fin 3, P ⟨i.val,by omega⟩ ⬝ᵥ P ⟨j.val,by omega⟩ = if i = j then s else 0

set_option maxHeartbeats 1200000 in
lemma exceptional {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (eq : 2*t^2 = r^2) :
    Octahedron (pts false r t) ∧ ringGroup ⊂ actions (pts false r t) false := by
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_,3*t^2,by positivity,?_⟩,?_,?_⟩
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;> norm_num [pts,sign] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pts,sign,dotProduct,Fin.sum_univ_three] <;>
      ring_nf <;> try rw [sq]
    all_goals linarith
  · rintro _ (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨_,_,allSteps false r t k,by simp⟩
    · exact ⟨_,_,allFlips false r t k,by simp⟩
  · intro h
    have ne : Equiv.swap (0:I) 3 ∉ ringGroup := by
      simp only [ringGroup,Set.mem_union,Set.mem_range]
      push Not
      decide
    apply ne
    apply h
    let A : M := !![-1/3,0,-2*r/(3*t);0,1,0;-2*r/(3*t),0,1/3]
    refine ⟨A,0,⟨?_,?_⟩,by simp⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_three,one_apply] <;>
        field_simp <;> nlinarith
    · intro i
      ext j
      fin_cases i <;> fin_cases j <;> norm_num [pts,sign,A,Equiv.swap_apply_def] <;>
        field_simp <;> nlinarith

def forms {L : Type*} (P : I → V) (proper : Bool) (labels : Set (I → L)) :
    Set (Set (I → L)) :=
  (fun f => (fun σ : Perm => f ∘ σ.symm) '' actions P proper) '' labels

theorem certificate (r t R T : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hR : 0 < R) (hT : 0 < T) (hn : 2*t^2 ≠ r^2) :
    let hex := pts false r 0
    let prism := pts true R T
    let two := pts false r t
    ringGroup.ncard = 12 ∧ half.ncard = 6 ∧
    actions hex false = ringGroup ∧ actions prism false = ringGroup ∧
    actions two false = ringGroup ∧ actions hex true = ringGroup ∧
    actions prism true = half ∧ actions two true = half ∧
    (∀ (L : Type*) (labels : Set (I → L)),
      forms hex false labels = forms prism false labels ∧
      forms prism false labels = forms two false labels ∧
      forms prism true labels = forms two true labels) ∧
    ∀ u : ℝ, 0 < u → 2*u^2 = r^2 →
      Octahedron (pts false r u) ∧ ringGroup ⊂ actions (pts false r u) false := by
  have a := @classify false r 0 hr (by simp) (by intro _; norm_num; exact (sq_pos_of_pos hr).ne)
  have b := @classify true R T hR (fun _ => hT) (by simp)
  have c := @classify false r t hr (by simp) (fun _ => hn)
  refine ⟨size.1,size.2,?_,?_,?_,?_,?_,?_,?_,fun _ hu e => exceptional hr hu e⟩
  all_goals simp [forms,a,b,c,ht.ne',hT.ne']
end Arche.Lessons.Astra.ChemShapes1.SixAlike
