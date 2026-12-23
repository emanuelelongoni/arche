import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Moulton
noncomputable section
abbrev Pt := ℝ × ℝ
abbrev Line := Option ℝ × ℝ
def bend (m : ℝ) := if m < 0 then 2*m else m
def g (m x : ℝ) := if x ≤ 0 then m*x else bend m*x
def Inc (p : Pt) (l : Line) := match l.1 with
  | none => p.1 = l.2
  | some m => p.2 = l.2 + g m p.1

lemma solve (a b y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃! x : ℝ, (if x < 0 then a*x else b*x) = y := by
  by_cases hy : y < 0
  · refine ⟨y/a,by dsimp only; rw [ite_eq_left (div_neg_of_neg_of_pos hy ha),mul_div_cancel₀ _ ha.ne'],?_⟩
    intro x h
    split at h
    · exact (eq_div_iff ha.ne').mpr (by linarith)
    · nlinarith
  · refine ⟨y/b,by dsimp only; rw [ite_eq_right (not_lt.mpr (div_nonneg (le_of_not_gt hy) hb.le)),
      mul_div_cancel₀ _ hb.ne'],?_⟩
    intro x h
    split at h
    · nlinarith
    · exact (eq_div_iff hb.ne').mpr (by linarith)

lemma slope (x z y : ℝ) (xz : x < z) : ∃! m, g m z - g m x = y := by
  let f (u : ℝ) := if u ≤ 0 then u else 2*u
  have pos : 0 < f z - f x := by unfold f; split_ifs <;> linarith
  have h (m : ℝ) : g m z - g m x =
      if m < 0 then (f z-f x)*m else (z-x)*m := by
    unfold g bend f
    split_ifs <;> ring
  simp_rw [h]
  exact solve _ _ _ pos (by linarith)

lemma join (p q : Pt) (ne : p ≠ q) : ∃! l, Inc p l ∧ Inc q l := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  wlog le : x ≤ z generalizing x y z w
  · simpa only [and_comm] using this z w x y ne.symm (le_of_not_ge le)
  rcases le.eq_or_lt with rfl|lt
  · refine ⟨(none,x),⟨rfl,rfl⟩,?_⟩
    rintro ⟨_|m,b⟩ h <;> simp [Inc] at * <;> grind
  obtain ⟨m,e,u⟩ := slope x z (w-y) lt
  refine ⟨(some m,y-g m x),by simp [Inc]; linarith,?_⟩
  rintro ⟨_|k,b⟩ h <;> simp [Inc] at h
  · grind
  have km := u k (by linarith)
  subst k
  simp
  linarith

lemma meet (m k b d : ℝ) (lt : m < k) :
    ∃ p, Inc p (some m,b) ∧ Inc p (some k,d) := by
  have pos : 0 < bend k - bend m := by unfold bend; split_ifs <;> linarith
  obtain ⟨x,h,_⟩ := solve (k-m) (bend k-bend m) (b-d) (by linarith) pos
  refine ⟨(x,b+g m x),rfl,?_⟩
  change b+g m x = d+g k x
  unfold g
  rcases lt_trichotomy x 0 with l|rfl|l
  · rw [ite_eq_left l] at h
    rw [ite_eq_left l.le,ite_eq_left l.le]; linarith
  · simp at h
    simp; linarith
  rw [ite_eq_right (not_lt.mpr l.le)] at h
  rw [ite_eq_right (not_le.mpr l),ite_eq_right (not_le.mpr l)]; linarith

def Apart (l k : Line) := ∀ p, Inc p l → ¬ Inc p k
lemma same (l k : Line) (dis : Apart l k) : l.1 = k.1 := by
  rcases l with ⟨_|m,b⟩ <;> rcases k with ⟨_|t,d⟩
  · rfl
  · exact False.elim (dis (b,d+g t b) rfl rfl)
  · exact False.elim (dis (d,b+g m d) rfl rfl)
  rcases lt_trichotomy m t with h|rfl|h
  · obtain ⟨p,a,c⟩ := meet m t b d h
    exact False.elim (dis p a c)
  · rfl
  obtain ⟨p,a,c⟩ := meet t m d b h
  exact False.elim (dis p c a)

lemma parallel (p : Pt) (l : Line) (off : ¬ Inc p l) :
    ∃! k, Inc p k ∧ Apart k l := by
  rcases l with ⟨_|m,b⟩
  · refine ⟨(none,p.1),⟨rfl,fun x a c => off (Eq.trans (Eq.symm a) c)⟩,?_⟩
    rintro ⟨d,y⟩ ⟨e,h⟩
    have : d = none := same _ _ h
    subst d
    exact Prod.ext rfl (Eq.symm e)
  refine ⟨(some m,p.2-g m p.1),?_,?_⟩
  · simp only [Apart,Inc] at *
    constructor
    · ring
    intro x e h
    apply off; linarith
  rintro ⟨d,y⟩ ⟨e,h⟩
  have : d = some m := same _ _ h
  subst d
  simp [Inc] at e ⊢
  linarith

lemma triangle : ¬ ∃ l, Inc (0,0) l ∧ Inc (1,0) l ∧ Inc (0,1) l := by
  rintro ⟨⟨_|m,b⟩,h⟩ <;> simp [Inc,g] at h <;> grind

def O : Pt := (-3,-2)
def A : Pt := (-2,-3)
def A' : Pt := (-1,-4)
def B : Pt := (-5,-18)
def B' : Pt := (-1,14)
def C : Pt := (-3,-4)
def C' : Pt := (-3,-8)
def P : Pt := (-1,2)
def Q : Pt := (-2,3)
def R : Pt := (1,0)
def axis : Line := (some (-1),1)
def Three (l : Line) (a b c : Pt) := Inc a l ∧ Inc b l ∧ Inc c l

lemma figure :
    Three (some (-1),-5) O A A' ∧ Three (some 8,22) O B B' ∧ Three (none,-3) O C C' ∧
    Three (some 5,7) A B P ∧ Three (none,-1) A' B' P ∧
    Three (some 7,17) B C Q ∧ Three (some 11,25) B' C' Q ∧
    Three (some 1,-1) C A R ∧ Three (some 2,-2) C' A' R ∧
    Three axis P Q (1,-1) ∧ ¬ Inc R axis ∧
    ¬ Inc C (some 5,7) ∧ ¬ Inc C' (none,-1) ∧
    ¬ Inc O (some 5,7) ∧ ¬ Inc O (some 7,17) ∧ ¬ Inc O (some 1,-1) := by
  norm_num [Three,Inc,O,A,A',B,B',C,C',P,Q,R,axis,g,bend]

lemma misses : ¬ ∃ l, Three l P Q R := by
  rintro ⟨l,p,q,r⟩
  have pq : P ≠ Q := by norm_num [P,Q]
  have e := (join P Q pq).unique (y₁ := l) (y₂ := axis) ⟨p,q⟩
    (by norm_num [Inc,P,Q,axis,g])
  subst l
  norm_num [Inc,R,axis,g,bend] at r

-- In homogeneous coordinates E p l is evaluation of the line form on the point vector.
-- A third vector on the join is a linear combination of the two generators.
structure Coordinates (K : Type*) [Field K] where
  E : Pt → Line → K
  zero : ∀ p l, E p l = 0 ↔ Inc p l
  span : ∀ a b c l, a ≠ b → Three l a b c →
    ∃ s t : K, ∀ k, E c k = s * E a k + t * E b k

variable {K : Type*} [Field K] (F : Coordinates K)
include F in
lemma normalize {a u : Pt} {l : Line} (h : Three l O a u) (ne : O ≠ a)
    (side : Line) (onA : Inc a side) (offU : ¬ Inc u side) :
    ∃ s : K, s ≠ 0 ∧ ∀ k, Inc a k → F.E u k = s * F.E O k := by
  obtain ⟨s,t,e⟩ := F.span O a u l ne h
  refine ⟨s,?_,fun k hk => by rw [e,(F.zero a k).mpr hk]; ring⟩
  intro z
  apply offU
  rw [← F.zero,e,z,(F.zero a side).mpr onA]
  ring

include F in
lemma side {a b u v x : Pt} {l k : Line} {s t : K}
    (sa : ∀ j, Inc a j → F.E u j = s * F.E O j)
    (tb : ∀ j, Inc b j → F.E v j = t * F.E O j)
    (sn : s ≠ 0) (tn : t ≠ 0) (uv : u ≠ v)
    (h : Three l a b x) (h' : Three k u v x) (off : ¬ Inc O l) :
    Inc x axis ↔ F.E u axis / s = F.E v axis / t := by
  obtain ⟨i,j,e⟩ := F.span u v x k uv h'
  have elim : (i*s+j*t)*F.E O l = 0 := by
    rw [← (F.zero x l).mpr h.2.2,e l,sa l h.1,tb l h.2.1]
    ring
  have rel := (mul_eq_zero.mp elim).resolve_right (mt (F.zero O l).mp off)
  have ni : i ≠ 0 := by
    intro z
    have zj : j = 0 := by simpa [z,tn] using rel
    have on (r : Line) : Inc x r := (F.zero x r).mp (by rw [e,z,zj]; ring)
    have impossible := on (none,x.1+1)
    simp [Inc] at impossible
  rw [← F.zero,e,div_eq_div_iff sn tn]
  constructor
  · intro hx
    apply mul_left_cancel₀ ni
    linear_combination t * hx - F.E v axis * rel
  intro eq
  apply mul_right_cancel₀ tn
  linear_combination i * eq + F.E v axis * rel

include F in
lemma impossible : False := by
  obtain ⟨oa,ob,oc,ab,ab',bc,bc',ca,ca',ax,miss,_,_,oab,obc,oca⟩ := figure
  obtain ⟨s,sn,sa⟩ := normalize F oa (by norm_num [O,A]) _ ab.1
    (by norm_num [Inc,A',g])
  obtain ⟨t,tn,tb⟩ := normalize F ob (by norm_num [O,B]) _ bc.1
    (by norm_num [Inc,B',g])
  obtain ⟨r,rn,rc⟩ := normalize F oc (by norm_num [O,C]) _ ca.1
    (by norm_num [Inc,C',g])
  have p := (side F sa tb sn tn (by norm_num [A',B']) ab ab' oab).mp ax.1
  have q := (side F tb rc tn rn (by norm_num [B',C']) bc bc' obc).mp ax.2.1
  exact miss ((side F rc sa rn sn (by norm_num [C',A']) ca ca' oca).mpr (p.trans q).symm)

-- An arbitrary field realization would supply these evaluations. A line kernel has
-- dimension at most two, and two distinct incident point vectors span it.
abbrev W (K : Type*) := Fin 3 → K
lemma homogeneous (v : Pt → W K) (f : Line → W K →ₗ[K] K)
    (nz : ∀ l, f l ≠ 0) (ev : ∀ p l, f l (v p) = 0 ↔ Inc p l)
    (ind : ∀ a b, a ≠ b → LinearIndependent K ![v a,v b]) : False := by
  apply impossible (K := K) (F := {E := fun p l => f l (v p),zero := ev,span := ?_})
  intro a b c l ne h
  let S := Submodule.span K ({v a,v b} : Set (W K))
  have sub : S ≤ (f l).ker := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl|rfl)
    · exact (ev a l).mpr h.1
    exact (ev b l).mpr h.2.1
  have dim : Module.finrank K S = 2 := by
    have d := finrank_span_eq_card (ind a b ne)
    have pair : Set.range ![v a,v b] = ({v a,v b} : Set (W K)) := by
      ext x
      simp [or_comm]
    rw [pair] at d
    simpa [S] using d
  have bound : Module.finrank K (f l).ker ≤ 2 := by
    have t := (f l).finrank_range_add_finrank_ker
    have pos : Module.finrank K (f l).range ≠ 0 :=
      fun z => nz l (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z))
    rw [show Module.finrank K (W K) = 3 by simp [W]] at t
    omega
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have hc : v c ∈ S := by rw [eq]; exact (ev c l).mpr h.2.2
  obtain ⟨s,t,e⟩ := Submodule.mem_span_pair.mp hc
  exact ⟨s,t,fun k => by rw [← e,map_add,map_smul,map_smul]; rfl⟩

-- The old lines retain their incidences, and the added line has no old points.
lemma completed {X Y : Type*} (J : X → Y → Prop) (i : Pt → X) (j : Line → Y)
    (old : ∀ p l, J (i p) (j l) ↔ Inc p l)
    (newLine : ∀ l, (∃ p, J (i p) l) → ∃ k, l = j k) :
    ¬ ∃ l, J (i P) l ∧ J (i Q) l ∧ J (i R) l := by
  rintro ⟨l,p,q,r⟩
  obtain ⟨k,rfl⟩ := newLine l ⟨P,p⟩
  exact misses ⟨k,(old P k).mp p,(old Q k).mp q,(old R k).mp r⟩

/-- geo.projective.moulton.proof. Affine axioms, failure of Desargues and
impossibility of a field representation even on the old points and lines. -/
theorem certificate (K : Type*) [Field K] :
    (∀ p q, p ≠ q → ∃! l, Inc p l ∧ Inc q l) ∧
    (∀ p l, ¬ Inc p l → ∃! k, Inc p k ∧ Apart k l) ∧
    (¬ ∃ l, Three l (0,0) (1,0) (0,1)) ∧ (¬ ∃ l, Three l P Q R) ∧
    ¬ ∃ (v : Pt → W K) (f : Line → W K →ₗ[K] K), (∀ l, f l ≠ 0) ∧
      (∀ p l, f l (v p) = 0 ↔ Inc p l) ∧
      (∀ a b, a ≠ b → LinearIndependent K ![v a,v b]) := by
  refine ⟨join,parallel,triangle,misses,?_⟩
  rintro ⟨v,f,nz,ev,ind⟩
  exact homogeneous v f nz ev ind

end
end Arche.Lessons.ProjectivePlanes.Moulton
