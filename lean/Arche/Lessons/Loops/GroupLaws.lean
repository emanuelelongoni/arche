import Mathlib
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.GroupLaws
open unitInterval
variable {X : Type*} [TopologicalSpace X] {a b c d : X}

lemma join {p p' : Path a b} {q q' : Path b c}
    (h : p.Homotopic p') (k : q.Homotopic q') : (p.trans q).Homotopic (p'.trans q') := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  refine ⟨{ toFun := fun x => if x.2.val ≤ 1/2 then
              (H.eval x.1).extend (2*x.2.val) else (K.eval x.1).extend (2*x.2.val-1)
            continuous_toFun := ?_
            map_zero_left := by simp [Path.trans]
            map_one_left := by simp [Path.trans]
            prop' := ?_ }⟩
  · exact continuous_if_le (continuous_subtypeVal.comp continuous_snd) continuous_const
      (H.toHomotopy.continuous.comp (by fun_prop)).continuousOn
      (K.toHomotopy.continuous.comp (by fun_prop)).continuousOn (by intro x hx; simp [hx])
  · intro t s hs
    rcases hs with hs|hs
    · simp [hs]
    · rw [Set.mem_singleton_iff] at hs
      norm_num [hs]

lemma timetable (p : Path a b) (φ : I → I) (hc : Continuous φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    (p.reparam φ hc h0 h1).Homotopic p := by
  let m (x : I × I) : I := ⟨(σ x.1:ℝ) * (φ x.2:ℝ) + (x.1:ℝ) * (x.2:ℝ),
    convex_Icc (0:ℝ) 1 (φ x.2).property x.2.property
      (σ x.1).property.1 x.1.property.1 (by simp)⟩
  refine ⟨{ toFun := fun x => p (m x)
            continuous_toFun := by unfold m; fun_prop
            map_zero_left := by simp [m]
            map_one_left := by simp [m]
            prop' := ?_ }⟩
  intro t s hs
  rcases hs with hs|hs
  · rw [hs]; simp [m,h0]
  · rw [Set.mem_singleton_iff] at hs
    rw [hs]; simp [m,h1]

lemma assoc (p : Path a b) (q : Path b c) (r : Path c d) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) := by
  let u (s : I) : ℝ := if s.val ≤ 1/4 then 2*s.val else
    if s.val ≤ 1/2 then s.val+1/4 else 1/2*(s.val+1)
  have cu : Continuous u := continuous_if_le (by fun_prop) (by fun_prop) (by fun_prop)
    (continuous_if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by grind)).continuousOn (by grind)
  have bu (s) : u s ∈ I := by
    unfold u; split_ifs <;> constructor <;> linarith [s.property.1,s.property.2]
  let φ (s) : I := ⟨u s,bu s⟩
  have h := timetable (p.trans (q.trans r)) φ (cu.subtype_mk bu)
    (by ext; norm_num [φ,u]) (by ext; norm_num [φ,u])
  refine Eq.mpr (congrArg (fun z => Path.Homotopic z (p.trans (q.trans r))) ?_) h
  ext s
  simp only [Path.trans_apply,Path.coe_reparam,Function.comp_apply,φ,u]
  split_ifs <;> first | (exfalso; linarith) | (congr 1; apply Subtype.ext; dsimp; ring) | rfl

lemma pause (p : Path a b) : (p.trans (Path.refl b)).Homotopic p := by
  let φ (s : I) : I := ⟨min (2*s.val) 1, le_min (mul_nonneg (by norm_num) s.property.1) zero_le_one,min_le_right _ _⟩
  have h := timetable p φ (by unfold φ; fun_prop)
    (by ext; simp [φ]) (by ext; norm_num [φ])
  refine Eq.mpr (congrArg (fun z => Path.Homotopic z p) ?_) h
  ext s
  simp only [Path.trans_apply, Path.coe_reparam, Function.comp_apply,φ,min_def]
  grind

lemma retrace (p : Path a b) : (p.trans p.symm).Homotopic (Path.refl a) := by
  let u (x : I × I) : ℝ := if x.2.val ≤ 1/2 then
    (1-x.1.val)*(2*x.2.val) else (1-x.1.val)*(2-2*x.2.val)
  have cu : Continuous u := by
    unfold u
    apply continuous_if_le <;> first | (intro x h; rw [h]; ring) | (apply Continuous.continuousOn; fun_prop) | fun_prop
  have bu (x) : u x ∈ I := by
    have mul (y : ℝ) (hy : y ∈ I) : (1-x.1.val)*y ∈ I :=
      ⟨mul_nonneg (sub_nonneg.mpr x.1.property.2) hy.1, (mul_le_of_le_one_left hy.1 (by linarith [x.1.property.1])).trans hy.2⟩
    unfold u; split_ifs <;> apply mul <;> constructor <;> linarith [x.2.property.1,x.2.property.2]
  refine ⟨{ toFun := fun x => p ⟨u x,bu x⟩
            continuous_toFun := p.continuous.comp (cu.subtype_mk bu)
            map_zero_left := ?_
            map_one_left := by simp [u]
            prop' := ?_ }⟩
  · intro s
    change p ⟨u (0,s),_⟩ = (p.trans p.symm) s
    simp only [Path.trans_apply,u,Path.symm_apply,show (↑(0:I):ℝ) = 0 from rfl,sub_zero,one_mul]
    split_ifs <;> congr 1; apply Subtype.ext; simp; ring
  · intro t s hs
    rcases hs with hs|hs
    · rw [hs]; simp [u]
    · rw [Set.mem_singleton_iff] at hs
      rw [hs]; norm_num [u]

/-- top.loops.group-laws.proof -/
theorem laws (p p' : Path a b) (q q' : Path b c) (r : Path c d) :
    (p.Homotopic p' → q.Homotopic q' → (p.trans q).Homotopic (p'.trans q')) ∧
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) ∧
    ((Path.refl a).trans p).Homotopic p ∧ p.Homotopic (p.trans (Path.refl b)) ∧
    (p.trans p.symm).Homotopic (Path.refl a) := by
  refine ⟨join,assoc p q r,?_,(pause p).symm,retrace p⟩
  simpa using (pause p.symm).symm₂





open Path.Homotopic.Quotient

/-- top.loops.group-laws.proof, the group of classes with the first factor traversed first. -/
@[instance_reducible] def loopGroup (b : X) : Group (Path.Homotopic.Quotient b b) := by
  letI : Mul (Path.Homotopic.Quotient b b) := ⟨Path.Homotopic.Quotient.trans⟩
  letI : Inv (Path.Homotopic.Quotient b b) := ⟨Path.Homotopic.Quotient.symm⟩
  letI : One (Path.Homotopic.Quotient b b) := ⟨mk (Path.refl b)⟩
  apply Group.ofLeftAxioms
  · intro x y z
    obtain ⟨p,rfl⟩ := mk_surjective x
    obtain ⟨q,rfl⟩ := mk_surjective y
    obtain ⟨r,rfl⟩ := mk_surjective z
    exact eq.mpr (assoc p q r)
  · intro x
    obtain ⟨p,rfl⟩ := mk_surjective x
    exact eq.mpr (laws p p p p p).2.2.1
  · intro x
    obtain ⟨p,rfl⟩ := mk_surjective x
    have H := retrace p.symm
    rw [Path.symm_symm] at H
    exact eq.mpr H

