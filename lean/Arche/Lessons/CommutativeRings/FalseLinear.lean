import Mathlib

namespace Arche.Lessons.CommutativeRings.FalseLinear

noncomputable section
open MvPolynomial
abbrev k := ZMod 2
abbrev R := MvPolynomial Bool k
def J : Ideal R := Ideal.span {X false * X true * (X false + X true)}
abbrev A := R ⧸ J
def q := Ideal.Quotient.mkₐ k J
def v (i : Bool) : A := q (X i)
abbrev x := v false
abbrev y := v true
def u := x^2 + x*y + y^2

lemma relation : x*y*(x+y) = 0 := by
  unfold x y v
  rw [← map_add,← map_mul,← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma generators : Algebra.adjoin k (Set.range v) = ⊤ := by
  have h : aeval v = q := by ext i; simp [v]
  rw [Algebra.adjoin_range_eq_range_aeval,h]
  exact top_unique (fun a _ => Ideal.Quotient.mk_surjective a)

lemma line (a b : Polynomial k) (h : a*b*(a+b) = 0) :
    ∃ φ : A →ₐ[k] Polynomial k, φ x = a ∧ φ y = b := by
  let f : R →ₐ[k] Polynomial k := aeval (fun i => if i then b else a)
  have le : J ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr (by
    rintro _ (rfl : _ = _)
    simp [RingHom.mem_ker,f,h])
  let φ := Ideal.Quotient.liftₐ J f (fun p hp => le hp)
  have e : φ.comp q = f := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨φ, ?_, ?_⟩
  · change (φ.comp q) (X false) = a
    simp [e,f]
  · change (φ.comp q) (X true) = b
    simp [e,f]


lemma axis : ∃ e : (A ⧸ Ideal.span ({x} : Set A)) ≃ₐ[k] Polynomial k,
    e (Ideal.Quotient.mk _ y) = Polynomial.X := by
  let I := Ideal.span ({x} : Set A)
  let π := Ideal.Quotient.mkₐ k I
  obtain ⟨φ,hx,hy⟩ := line 0 Polynomial.X (by simp)
  have le : I ≤ RingHom.ker φ.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  let f := Ideal.Quotient.liftₐ I φ (fun p hp => le hp)
  let g : Polynomial k →ₐ[k] A ⧸ I := Polynomial.aeval (π y)
  have e : f.comp π = φ := Ideal.Quotient.liftₐ_comp _ _ _
  have py : f (π y) = Polynomial.X := (DFunLike.congr_fun e y).trans hy
  have px : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have left : g.comp (φ.comp q) = π.comp q := by
    ext i
    cases i
    · change g (φ x) = π x
      rw [hx,map_zero,px]
    · change g (φ y) = π y
      rw [hy,Polynomial.aeval_X]
  have right : f.comp g = AlgHom.id k _ := by
    ext : 1
    rw [AlgHom.comp_apply, Polynomial.aeval_X]
    exact py
  refine ⟨AlgEquiv.ofAlgHom f g right ?_,py⟩
  apply AlgHom.ext
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  change g ((f.comp π) (q p)) = π (q p)
  rw [e]
  exact DFunLike.congr_fun left p

lemma twice (a : A) : a+a = 0 := by
  have h : (1 : k) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun c : k => c • a) h

lemma forms (a : A) (ha : a ∈ Submodule.span k (Set.range v)) :
    a = 0 ∨ a = x ∨ a = y ∨ a = x+y := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ha
  have cases2 (b : k) : b = 0 ∨ b = 1 := by revert b; decide
  rw [Fintype.sum_bool]
  rcases cases2 (c false) with h|h <;> rcases cases2 (c true) with g|g <;>
    simp [g,h,x,y,add_comm]

lemma pair {a b : A} (ha : a ∈ Submodule.span k (Set.range v))
    (hb : b ∈ Submodule.span k (Set.range v)) : a*b*(a+b) = 0 := by
  have h : x+(x+y) = y := by rw [← add_assoc,twice,zero_add]
  have g : y+(x+y) = x := by rw [add_left_comm,twice,add_zero]
  rcases forms a ha with rfl|rfl|rfl|rfl <;> rcases forms b hb with rfl|rfl|rfl|rfl <;>
    (try simp only [zero_mul,mul_zero,twice,h,g,add_comm (x+y) x,add_comm (x+y) y]) <;>
    linear_combination relation

lemma dimension {d : ℕ} (w : Fin d → A) (hw : ∀ i, w i ∈ Submodule.span k (Set.range v))
    (hi : AlgebraicIndependent k w) : Subsingleton (Fin d) := by
  constructor
  intro i j
  by_contra hn
  have he := algebraicIndependent_iff.mp hi (X i * X j * (X i + X j))
    (by simpa using pair (hw i) (hw j))
  have hz := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have hh := congrArg (eval (fun t => if t = i then (1 : k) else 0)) hz
  simp [Ne.symm hn] at hh

lemma kill (a : A) (ha : a ∈ Submodule.span k (Set.range v)) :
    ∃ φ : A →ₐ[k] Polynomial k, φ a = 0 ∧ ∃ t, φ t = Polynomial.X := by
  rcases forms a ha with rfl|rfl|rfl|rfl
  · obtain ⟨e,he⟩ := axis
    exact ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ k _),map_zero _,y,he⟩
  · obtain ⟨e,he⟩ := axis
    let π := Ideal.Quotient.mkₐ k (Ideal.span ({x} : Set A))
    have hx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    exact ⟨e.toAlgHom.comp π,by rw [AlgHom.comp_apply,hx,map_zero],y,he⟩
  · obtain ⟨φ,hx,hy⟩ := line Polynomial.X 0 (by simp)
    exact ⟨φ,hy,x,hx⟩
  · have h : (Polynomial.X : Polynomial k) + Polynomial.X = 0 := by
      have h : (1 : k) + 1 = 0 := by decide
      simpa [add_smul] using congrArg (fun c : k => c • (Polynomial.X : Polynomial k)) h
    obtain ⟨φ,hx,hy⟩ := line Polynomial.X Polynomial.X (by rw [h,mul_zero])
    exact ⟨φ,by rw [map_add,hx,hy,h],x,hx⟩

lemma impossible {d : ℕ} (w : Fin d → A)
    (hw : ∀ i, w i ∈ Submodule.span k (Set.range v)) (hi : AlgebraicIndependent k w)
    (hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range w)) A) : False := by
  have := dimension w hw hi
  obtain ⟨φ,hφ,t,ht⟩ : ∃ φ : A →ₐ[k] Polynomial k, (∀ i, φ (w i) = 0) ∧
      ∃ t, φ t = Polynomial.X := by
    cases isEmpty_or_nonempty (Fin d) with
    | inl h =>
      obtain ⟨φ,_,he⟩ := line 0 Polynomial.X (by simp)
      exact ⟨φ,fun i => isEmptyElim i,y,he⟩
    | inr h =>
      obtain ⟨i⟩ := h
      obtain ⟨φ,he,hx⟩ := kill _ (hw i)
      exact ⟨φ,fun j => by rw [Subsingleton.elim j i,he],hx⟩
  let D := Algebra.adjoin k (Set.range w)
  let r := (Polynomial.evalRingHom (0 : k)).comp (φ.toRingHom.comp (algebraMap D A))
  have eq : (algebraMap k (Polynomial k)).comp r = φ.toRingHom.comp (algebraMap D A) := by
    apply RingHom.ext
    intro a
    change Polynomial.C (Polynomial.eval 0 (φ a.val)) = φ a.val
    have hc (z : A) (hz : z ∈ D) : Polynomial.C (Polynomial.eval 0 (φ z)) = φ z := by
      induction hz using Algebra.adjoin_induction with
      | mem z h => obtain ⟨i,rfl⟩ := h; simp [hφ]
      | algebraMap c => rw [φ.commutes]; simp
      | add a b _ _ ha hb => rw [map_add,Polynomial.eval_add,map_add,ha,hb]
      | mul a b _ _ ha hb => rw [map_mul,Polynomial.eval_mul,map_mul,ha,hb]
    exact hc a a.property
  have h := IsIntegral.map_of_comp_eq r φ.toRingHom eq (hint.isIntegral t)
  change IsIntegral k (φ t) at h
  rw [ht] at h
  exact Polynomial.transcendental_X k h.isAlgebraic

def D := Algebra.adjoin k ({u} : Set A)

lemma cubicAux {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (b : B) (t : S) (ht : t^3 = algebraMap B S b*t) : IsIntegral B t := by
  refine ⟨Polynomial.X^3 - Polynomial.C b * Polynomial.X, Polynomial.monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    exact_mod_cast (show (Polynomial.C b * Polynomial.X).natDegree < 3 from
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_X_le.trans_lt (by decide)))
  · rw [← Polynomial.aeval_def]
    rw [map_sub,map_pow,Polynomial.aeval_X,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
    exact sub_eq_zero.mpr ht

lemma cubic (t : A) (ht : t^3 = u*t) : IsIntegral D t :=
  cubicAux (⟨u,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : D) t ht

lemma quadratic : Transcendental k u ∧ Algebra.IsIntegral D A := by
  constructor
  · obtain ⟨φ,hx,hy⟩ := line 0 Polynomial.X (by simp)
    intro ha
    have h := ha.algHom φ
    simp [u,hx,hy] at h
    exact (Polynomial.transcendental_X k).pow (n := 2) (by decide) h
  · have ix : IsIntegral D x := cubic x (by unfold u; linear_combination -relation)
    have iy : IsIntegral D y := cubic y (by unfold u; linear_combination -relation)
    have le : Algebra.adjoin k (Set.range v) ≤ (integralClosure D A).restrictScalars k := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      cases i
      · exact ix
      · exact iy
    rw [generators] at le
    exact ⟨fun _ => le Algebra.mem_top⟩

/-- ring.comm.false-linear.witness, including the quadratic replacement. -/
theorem witness :
    Nontrivial A ∧ Algebra.adjoin k (Set.range v) = ⊤ ∧
    (¬ ∃ (d : ℕ) (w : Fin d → A), (∀ i, w i ∈ Submodule.span k (Set.range v)) ∧
      AlgebraicIndependent k w ∧ Algebra.IsIntegral (Algebra.adjoin k (Set.range w)) A) ∧
    Transcendental k u ∧ Algebra.IsIntegral D A := by
  obtain ⟨φ,_,_⟩ := line 0 Polynomial.X (by simp)
  refine ⟨⟨⟨0,1,fun h => zero_ne_one (α := Polynomial k)
    (by simpa using congrArg φ h)⟩⟩, generators, ?_, quadratic⟩
  rintro ⟨_,w,hw,hi,ht⟩
  exact impossible w hw hi ht

end

end Arche.Lessons.CommutativeRings.FalseLinear
