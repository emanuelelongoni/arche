import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.FalseChoice
noncomputable section

def I : ℍ := ⟨0,1,0,0⟩
def J : ℍ := ⟨0,0,1,0⟩
def K : ℍ := ⟨0,0,0,1⟩

def turn (n : ℍ) (t : ℝ) : ℍ := cos t • (1 : ℍ) + sin t • n
def act (q v : ℍ) := q * v * star q

lemma compose (p q v : ℍ) : act (p*q) v = act p (act q v) := by
  simp [act, star_mul, mul_assoc]

lemma unitSq (q : ℍ) : ‖q‖ = 1 ↔ normSq q = 1 := by
  rw [normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h, one_mul]
  · intro h; nlinarith [norm_nonneg q]

def Axis (n : ℍ) := n.re = 0 ∧ ‖n‖ = 1

lemma sides {q : ℍ} (h : ‖q‖ = 1) : star q * q = 1 ∧ q * star q = 1 := by
  rw [star_mul_self, self_mul_star, (unitSq q).mp h]; simp

lemma negative (q v : ℍ) : act (-q) v = act q v := by simp [act]

lemma undo {q : ℍ} (h : ‖q‖ = 1) (v : ℍ) : act (star q) (act q v) = v := by
  rw [← compose, (sides h).1]; simp [act]

lemma commute {q v : ℍ} (h : ‖q‖ = 1) : act q v = v ↔ q*v = v*q := by
  constructor
  · intro e
    calc
      q*v = act q v * q := by rw [act, mul_assoc (q*v), (sides h).1, mul_one]
      _ = v*q := by rw [e]
  · intro e; rw [act, e, mul_assoc, (sides h).2, mul_one]

lemma circle {x y : ℝ} (h : x^2+y^2 = 1) : ∃ t, cos t = x ∧ sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have u : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, h]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa [u, z] using (show cos z.arg = x from by
      simpa only [u, one_mul] using Complex.norm_mul_cos_arg z)
  · simpa only [u, one_mul] using Complex.norm_mul_sin_arg z

lemma turnUnit {n : ℍ} (hn : Axis n) (t : ℝ) : ‖turn n t‖ = 1 := by
  have h := (unitSq n).mp hn.2
  rw [normSq_def', hn.1] at h
  rw [unitSq, normSq_def']
  simp [turn, hn.1]
  linear_combination sin t ^ 2 * h + sin_sq_add_cos_sq t
lemma central {r : ℍ} (h : ‖r‖ = 1) (e : ∀ v : ℍ, v.re = 0 → act r v = v) :
    r = 1 ∨ r = -1 := by
  have a := (commute h).mp (e I rfl)
  have b := (commute h).mp (e J rfl)
  have y := congrArg (fun x : ℍ => x.imK) a
  have z := congrArg (fun x : ℍ => x.imJ) a
  have x := congrArg (fun x : ℍ => x.imK) b
  simp [I,J] at x y z
  have X : r.imI = 0 := by linarith
  have Y : r.imJ = 0 := by linarith
  have Z : r.imK = 0 := by linarith
  rw [unitSq, normSq_def', X,Y,Z] at h
  have d : r.re = 1 ∨ r.re = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq; nlinarith
  rcases d with d|d
  · left; ext <;> simp [X,Y,Z,d]
  · right; ext <;> simp [X,Y,Z,d]

lemma signs {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (∀ v : ℍ, v.re = 0 → act p v = act q v) ↔ p = q ∨ p = -q := by
  constructor
  · intro e
    have u : ‖star q * p‖ = 1 := by rw [norm_mul, Quaternion.norm_star, hp,hq,one_mul]
    have f : ∀ v : ℍ, v.re = 0 → act (star q * p) v = v := by
      intro v hv; rw [compose, e v hv, undo hq]
    have back : q * (star q * p) = p := by rw [← mul_assoc, (sides hq).2, one_mul]
    rcases central u f with a|a
    · left; rw [← back,a,mul_one]
    · right; rw [← back,a,mul_neg,mul_one]
  · rintro (rfl|rfl) v _ <;> simp [negative]

abbrev Pure := {v : ℍ // v.re = 0}
def rho (q : ℍ) : Pure → ℍ := fun v => act q v
abbrev Rot := {A : Pure → ℍ // ∃ q, ‖q‖ = 1 ∧ rho q = A}

set_option maxHeartbeats 600000 in
/-- geo.quaternions.false-choice.witness. No section for the rotation image. -/
theorem noChoice : ¬ ∃ s : Rot → ℍ, Continuous s ∧
    ∀ A, ‖s A‖ = 1 ∧ rho (s A) = A.val := by
  rintro ⟨s,hs,right⟩
  have hk : Axis K := ⟨rfl, by rw [unitSq,normSq_def']; norm_num [K]⟩
  let q := fun t : ℝ => turn K (t/2)
  have u (t) : ‖q t‖ = 1 := turnUnit hk _
  let A : ℝ → Rot := fun t => ⟨rho (q t), q t, u t, rfl⟩
  have cq : Continuous q := by unfold q turn; fun_prop
  have ca : Continuous A := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    change Continuous fun t => q t * v.val * star (q t)
    exact (cq.mul continuous_const).mul cq.star
  let eps := fun t => (s (A t) * star (q t)).re
  have ce : Continuous eps := Quaternion.continuous_re.comp ((hs.comp ca).mul cq.star)
  have sign (t) : eps t = 1 ∨ eps t = -1 := by
    have d := (signs (right (A t)).1 (u t)).mp (fun v hv =>
      congrFun (right (A t)).2 ⟨v,hv⟩)
    unfold eps
    rcases d with d|d <;> simp [d, (sides (u t)).2]
  have zero : q 0 = 1 := by simp [q,turn]
  have last : q (2*π) = -1 := by simp [q,turn]
  have loop : A (2*π) = A 0 := by
    apply Subtype.ext
    change rho (q _) = rho (q _)
    rw [zero,last]; funext v; exact negative _ _
  have opp : eps (2*π) = -eps 0 := by simp [eps,loop,last,zero]
  have mid : (0:ℝ) ∈ Set.uIcc (eps 0) (eps (2*π)) := by
    rw [opp, Set.mem_uIcc]; rcases sign 0 with h|h <;> rw [h] <;> norm_num
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc (f := eps) (a := 0) (b := 2*π)
    ce.continuousOn mid
  rcases sign t with h|h <;> linarith

abbrev Sphere := {q : ℍ // ‖q‖ = 1}
def proj (q : Sphere) : Rot := ⟨rho q, q, q.property, rfl⟩
def flip (q : Sphere) : Sphere := ⟨-q.val,by rw [norm_neg,q.property]⟩

lemma fibre (p q : Sphere) : proj p = proj q ↔ p = q ∨ p = flip q := by
  rw [Subtype.ext_iff,Subtype.ext_iff (a1 := p) (a2 := q),Subtype.ext_iff (a1 := p) (a2 := flip q)]
  change rho p = rho q ↔ p.val = q.val ∨ p.val = -q.val
  rw [← signs p.property q.property]
  exact ⟨fun h v hv => congrFun h ⟨v,hv⟩,fun h => funext fun v => h _ v.property⟩

set_option maxHeartbeats 600000 in
lemma cover : IsCoveringMap proj := by
  have : CompactSpace Sphere := by
    have e : {q : ℍ | ‖q‖ = 1} = Metric.sphere (0:ℍ) 1 := by ext; simp
    exact isCompact_iff_compactSpace.mp (show IsCompact {q : ℍ | ‖q‖ = 1} from by rw [e]; exact isCompact_sphere _ _)
  have valC : Continuous (fun p : Sphere => p.val) := continuous_subtypeVal
  have c : Continuous proj := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    change Continuous fun p : Sphere => p.val * v.val * star p.val
    exact (valC.mul continuous_const).mul valC.star
  have onto : Function.Surjective proj := by
    rintro ⟨A,q,hq,rfl⟩; exact ⟨⟨q,hq⟩,rfl⟩
  have op : IsOpenMap proj := by
    intro U hU
    rw [← (c.isClosedMap.isQuotientMap c onto).isOpen_preimage]
    have sat : proj ⁻¹' (proj '' U) = U ∪ flip ⁻¹' U := by
      ext q
      simp only [Set.mem_preimage,Set.mem_image,fibre,Set.mem_union]
      exact ⟨by rintro ⟨p,h,rfl|rfl⟩; exact Or.inl h; exact Or.inr h,
        by rintro (h|h); exact ⟨q,h,Or.inl rfl⟩; exact ⟨flip q,h,Or.inr rfl⟩⟩
    rw [sat]
    exact hU.union (hU.preimage (show Continuous flip from valC.neg.subtype_mk _))
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro q
  let U : Set Sphere := {p | 0 < (p.val * star q.val).re}
  have o : IsOpen U := isOpen_lt continuous_const
    (Quaternion.continuous_re.comp (valC.mul continuous_const))
  have mem : q ∈ U := by change 0 < (q.val * star q.val).re; rw [(sides q.property).2]; exact zero_lt_one
  refine ⟨U,o.mem_nhds mem,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (c.comp continuous_subtypeVal) ?_ (op.comp o.isOpenMap_subtypeVal)⟩
  rintro ⟨p,hp⟩ ⟨r,hr⟩ e
  rcases (fibre p r).mp e with h|h
  · exact Subtype.ext h
  · subst p
    change 0 < ((-r.val) * star q.val).re at hp
    rw [neg_mul,re_neg] at hp
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (le_of_lt (show 0 < (r.val * star q.val).re from hr)))) hp)

/-- geo.quaternions.false-choice.witness. Continuous choice along an individual path. -/
theorem lift (γ : C(unitInterval, Rot)) (q : Sphere) (h : γ 0 = proj q) :
    ∃ f : C(unitInterval, Sphere), proj ∘ f = γ ∧ f 0 = q :=
  cover.exists_path_lifts γ q h

/-- geo.quaternions.false-choice.witness. The explicit two-turn lift closes. -/
theorem twice : turn K (4*π/2) = turn K 0 := by
  rw [show 4*π/2 = 2*π by ring]; simp [turn]

end
end Arche.Lessons.Quaternions.FalseChoice