import Mathlib

noncomputable section
open scoped RealInnerProductSpace
namespace Arche.Lessons.Reflections.SimpleRoots

/-- Root data from grp.reflections.roots. P lists one sign of every root.
Minimality is expressed by the impossibility of omitting a generator. -/
structure Roots (G E I : Type) [Group G] [Fintype G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I] where
  A : G →* E ≃ₗ[ℝ] E
  iso : ∀ g x y, ⟪A g x, A g y⟫ = ⟪x,y⟫
  P : Finset E
  v : E
  pos : ∀ x ∈ P, 0 < ⟪v,x⟫
  unit : ∀ x ∈ P, ‖x‖ = 1
  signs : ∀ g x, x ∈ P → A g x ∈ P ∨ -A g x ∈ P
  d : I → E
  mem : ∀ i, d i ∈ P
  cone : ∀ x ∈ P, ∃ f : I → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i • d i = x
  minimal : ∀ i (f : I → ℝ), (∀ j, 0 ≤ f j) → f i = 0 → ∑ j, f j • d j ≠ d i
  refl : E → G
  formula : ∀ x ∈ P, ∀ y, A (refl x) y = y - (2 * ⟪x,y⟫) • x
  invol : ∀ x ∈ P, refl x * refl x = 1
  conj : ∀ g x, x ∈ P → A g x ∈ P → refl (A g x) = g * refl x * g⁻¹
  generate : ∀ g, ∃ l : List {x // x ∈ P}, (l.map fun x => refl x.val).prod = g

variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
def Roots.s (i : I) := R.refl (R.d i)
def Roots.word (l : List I) := (l.map R.s).prod
@[simp] lemma Roots.nil : R.word [] = 1 := rfl
@[simp] lemma Roots.cons (i : I) (l) : R.word (i :: l) = R.s i * R.word l := rfl
@[simp] lemma Roots.append (l k) : R.word (l ++ k) = R.word l * R.word k := by
  simp [Roots.word]
@[simp] lemma Roots.sq (i) : R.s i * R.s i = 1 := R.invol _ (R.mem i)
@[simp] lemma Roots.act (g h : G) (x) : R.A (g*h) x = R.A g (R.A h x) := by simp
@[simp] lemma Roots.flip (i) : R.A (R.s i) (R.d i) = -R.d i := by
  rw [Roots.s, R.formula _ (R.mem i), real_inner_self_eq_norm_sq, R.unit _ (R.mem i)]
  norm_num
  module

open Classical in
def bump (i : I) (a : ℝ) (j : I) := if i = j then a else 0
lemma shift (i : I) (a : ℝ) (f : I → ℝ) :
    ∑ j, (f j + bump i a j) • R.d j = ∑ j, f j • R.d j + a • R.d i := by
  classical
  simp [add_smul, Finset.sum_add_distrib, bump, ite_smul]

lemma dot (x : E) (f : I → ℝ) :
    ⟪x, ∑ i, f i • R.d i⟫ = ∑ i, f i * ⟪x,R.d i⟫ := by
  simp [inner_sum, real_inner_smul_right]

lemma omitRoot (i j : I) (h : i ≠ j) (a b : ℝ) (hb : 0 < b)
    (hp : a • R.d i - b • R.d j ∈ R.P) : False := by
  classical
  obtain ⟨f,hf,he⟩ := R.cone _ hp
  let t := fun k => f k + bump i (-f i) k
  have ht : ∀ k, 0 ≤ t k := by
    intro k
    by_cases e : i = k
    · subst k; simp [t,bump]
    simpa [t,bump,e] using hf k
  have eq : ∑ k, t k • R.d k = (a - f i) • R.d i - b • R.d j := by
    unfold t
    rw [shift, he]; module
  have lower : 0 < a - f i := by
    have H : 0 ≤ ⟪R.v, ∑ k, t k • R.d k⟫ := by
      rw [dot]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ht k) (R.pos _ (R.mem k)).le
    rw [eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at H
    exact pos_of_mul_pos_left (by linarith [mul_pos hb (R.pos _ (R.mem j))] :
      0 < (a - f i) * ⟪R.v,R.d i⟫) (R.pos _ (R.mem i)).le
  apply R.minimal i (fun k => (a - f i)⁻¹ * (t k + bump j b k))
  · intro k
    apply mul_nonneg (inv_nonneg.mpr lower.le) (add_nonneg (ht k) _)
    unfold bump; split <;> positivity
  · simp [t,bump,Ne.symm h]
  · simp_rw [mul_smul]
    rw [← Finset.smul_sum, shift, eq, sub_add_cancel, inv_smul_smul₀ lower.ne']

lemma angles (i j : I) (h : i ≠ j) : ⟪R.d i,R.d j⟫ ≤ 0 := by
  by_contra! hpos
  have H := R.signs (R.s i) _ (R.mem j)
  rw [Roots.s, R.formula _ (R.mem i), neg_sub] at H
  rcases H with H|H
  · exact omitRoot R j i h.symm 1 _ (by positivity : 0 < 2 * ⟪R.d i,R.d j⟫) (by simpa using H)
  · exact omitRoot R i j h _ 1 one_pos (by simpa using H)

lemma independence : LinearIndependent ℝ R.d := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  let p := fun i => max (f i) 0
  let q := fun i => max (-f i) 0
  have hp (i) : 0 ≤ p i := le_max_right _ _
  have hq (i) : 0 ≤ q i := le_max_right _ _
  have eq : ∑ i, p i • R.d i = ∑ i, q i • R.d i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    convert hf using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_smul, show p i - q i = f i by unfold p q; grind]
  have H : ⟪∑ i, p i • R.d i, ∑ i, q i • R.d i⟫ ≤ 0 := by
    rw [sum_inner]
    apply Finset.sum_nonpos
    intro i _
    rw [real_inner_smul_left, dot, Finset.mul_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases h : i = j
    · subst j
      rcases le_total (f i) 0 with e|e
      · simp [p,e]
      · simp [q,e]
    exact mul_nonpos_of_nonneg_of_nonpos (hp i)
      (mul_nonpos_of_nonneg_of_nonpos (hq j) (angles R i j h))
  rw [eq, real_inner_self_eq_norm_sq] at H
  have z : ∑ i, q i • R.d i = 0 := norm_eq_zero.mp (by nlinarith)
  have zero (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (e : ∑ i, t i • R.d i = 0) (i) : t i = 0 := by
    have B := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => mul_nonneg (ht j) (R.pos _ (R.mem j)).le) (Finset.mem_univ i)
    rw [← dot, e, inner_zero_right] at B
    exact le_antisymm (le_of_not_gt fun h => (mul_pos h (R.pos _ (R.mem i))).not_ge B) (ht i)
  intro i
  have a := zero p hp (eq.trans z) i
  have b := zero q hq z i
  unfold p at a
  unfold q at b
  grind

lemma unique (f g : I → ℝ) : ∑ i, f i • R.d i = ∑ i, g i • R.d i → ∀ i, f i = g i := (Fintype.linearIndependent_iffₛ.mp (independence R)) f g

lemma off (i) (x) (hx : x ∈ R.P) (hne : x ≠ R.d i) :
    R.A (R.s i) x ∈ R.P ∧ R.A (R.s i) x ≠ R.d i := by
  classical
  obtain ⟨f,hf,ef⟩ := R.cone _ hx
  obtain ⟨j,hj,hpos⟩ : ∃ j, i ≠ j ∧ 0 < f j := by
    by_contra! h
    have eq : x = f i • R.d i := by
      rw [← ef, Finset.sum_eq_single i]
      · intro j _ hj
        rw [le_antisymm (h j hj.symm) (hf j), zero_smul]
      · simp
    have e := R.unit _ hx
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf i), R.unit _ (R.mem i), mul_one] at e
    exact hne (by rw [eq,e,one_smul])
  let t := fun k => f k + bump i (-(2 * ⟪R.d i,x⟫)) k
  have et : ∑ k, t k • R.d k = R.A (R.s i) x := by
    unfold t
    rw [shift, ef, Roots.s, R.formula _ (R.mem i), neg_smul, sub_eq_add_neg]
  have tj : 0 < t j := by simpa [t,bump,hj]
  constructor
  · rcases R.signs (R.s i) _ hx with h|h
    · exact h
    obtain ⟨g,hg,eg⟩ := R.cone _ h
    have e := unique R t (fun k => -g k) (by simp [neg_smul,eg,et]) j
    linarith [hg j]
  · intro h
    have e := unique R t (bump i 1) (by rw [et,h]; simp [bump,ite_smul]) j
    simp [bump,hj] at e
    exact tj.ne' e

@[simp] lemma Roots.invS (i) : (R.s i)⁻¹ = R.s i := inv_eq_of_mul_eq_one_right (R.sq i)
@[simp] lemma Roots.rev (l) : R.word l.reverse = (R.word l)⁻¹ := by
  induction l <;> simp [*]

lemma orbit (x) (hx : x ∈ R.P) : ∃ l i, R.A (R.word l) (R.d i) = x := by
  classical
  choose f hf ef using R.cone
  let c (y : E) := if h : y ∈ R.P then f y h else (0 : I → ℝ)
  have ec (y) (hy : y ∈ R.P) : ∑ i, c y i • R.d i = y := by simpa [c,hy] using ef y hy
  let S := R.P.filter fun y => ∃ l, R.A (R.word l) x = y
  obtain ⟨y,hy,minimal⟩ := S.exists_min_image (fun z => ∑ i, c z i)
    ⟨x,Finset.mem_filter.mpr ⟨hx,[],by simp⟩⟩
  obtain ⟨hp,l,hl⟩ := Finset.mem_filter.mp hy
  obtain ⟨i,hi⟩ : ∃ i, 0 < ⟪R.d i,y⟫ := by
    by_contra! h
    have H : ⟪∑ i, c y i • R.d i,y⟫ ≤ 0 := by
      rw [sum_inner]
      apply Finset.sum_nonpos
      intro i _
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by simpa [c,hp] using hf y hp i) (h i)
    rw [ec _ hp, real_inner_self_eq_norm_sq, R.unit _ hp] at H
    norm_num at H
  by_cases e : y = R.d i
  · exact ⟨l.reverse,i,by rw [← e,← hl,R.rev,← R.act]; simp⟩
  have hz := (off R i y hp e).1
  have M := minimal _ (Finset.mem_filter.mpr ⟨hz,i::l,by simp [hl]⟩)
  have eq : c (R.A (R.s i) y) = fun j => c y j + bump i (-(2 * ⟪R.d i,y⟫)) j := by
    apply funext
    apply unique R
    rw [ec _ hz, shift, ec _ hp, Roots.s,R.formula _ (R.mem i),neg_smul,sub_eq_add_neg]
  simp only [eq,Finset.sum_add_distrib] at M
  simp [bump] at M
  linarith

lemma words (g : G) : ∃ l, R.word l = g := by
  obtain ⟨l,rfl⟩ := R.generate g
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨u,i,hu⟩ := orbit R _ x.property
    have h := R.conj (R.word u) _ (R.mem i) (hu.symm ▸ x.property : R.A (R.word u) (R.d i) ∈ R.P)
    rw [hu] at h
    exact ⟨u ++ [i] ++ u.reverse ++ k, by simp [hk,h,Roots.s,mul_assoc]⟩

/-- grp.reflections.simple-roots.proof — angles, coordinates, permutation and generation. -/
theorem simpleRoots :
    (∀ i j, i ≠ j → ⟪R.d i,R.d j⟫ ≤ 0) ∧ LinearIndependent ℝ R.d ∧
    (∀ x, x ∈ R.P ∨ -x ∈ R.P → ∃! f : I → ℝ, ∑ i, f i • R.d i = x ∧
      ((∀ i, 0 ≤ f i) ∨ ∀ i, f i ≤ 0)) ∧
    (∀ i, R.A (R.s i) (R.d i) = -R.d i ∧
      Set.BijOn (R.A (R.s i)) {x | x ∈ R.P ∧ x ≠ R.d i} {x | x ∈ R.P ∧ x ≠ R.d i}) ∧
    (∀ x, x ∈ R.P ∨ -x ∈ R.P → ∃ l i, R.A (R.word l) (R.d i) = x) ∧
    ∀ g, ∃ l, R.word l = g := by
  refine ⟨angles R, independence R, ?_, ?_, ?_, words R⟩
  · intro x h
    suffices ∃ f : I → ℝ, ∑ i, f i • R.d i = x ∧
        ((∀ i, 0 ≤ f i) ∨ ∀ i, f i ≤ 0) by
      obtain ⟨f,hf⟩ := this
      exact ⟨f,hf,fun g hg => funext (unique R g f (hg.1.trans hf.1.symm))⟩
    rcases h with h|h
    · obtain ⟨f,a,b⟩ := R.cone _ h
      exact ⟨f,b,.inl a⟩
    obtain ⟨f,a,b⟩ := R.cone _ h
    exact ⟨fun i => -f i, by simp [neg_smul,b],.inr fun i => neg_nonpos.mpr (a i)⟩
  · intro i
    refine ⟨R.flip i, fun x h => off R i x h.1 h.2, (R.A _).injective.injOn, ?_⟩
    intro x h
    exact ⟨_,off R i x h.1 h.2,by rw [← R.act]; simp⟩
  · rintro x (h|h)
    · exact orbit R _ h
    obtain ⟨l,i,e⟩ := orbit R _ h
    exact ⟨l ++ [i],i,by simp [e]⟩
end Arche.Lessons.Reflections.SimpleRoots
