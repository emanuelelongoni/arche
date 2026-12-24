import Mathlib

namespace Arche.Lessons.Forms.Reflections
open LinearMap Module
open scoped Classical
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {B : LinearMap.BilinForm K V}

abbrev Normal (B : LinearMap.BilinForm K V) := {u : V // B u u ≠ 0}

def r (u : Normal B) (v : V) : V :=
  v - (2 * B v u / B u u) • (u : V)

lemma invol (u : Normal B) : Function.Involutive (r u) := by
  intro v
  have hn := u.property
  have m : B (r u v) u = - B v u := by
    simp [r,div_mul_cancel₀ _ hn]; ring
  change r u v - (2 * B (r u v) u / B u u) • (u : V) = v
  rw [m,mul_neg,neg_div,neg_smul,sub_neg_eq_add]
  exact sub_add_cancel _ _

def mirror (u : Normal B) : V ≃ₗ[K] V where
  toFun := r u
  invFun := r u
  left_inv := invol u
  right_inv := invol u
  map_add' x y := by simp [r,mul_add,add_div,add_smul]; abel
  map_smul' t x := by
    simp [r,smul_sub,smul_smul]
    ring_nf

/-- lin.forms.reflections-move.proof, step 1. -/
theorem reflection (s : B.IsSymm) (u : Normal B) :
    (∀ v, B (mirror u v) (mirror u v) = B v v) ∧
    mirror u u = -(u : V) ∧ ∀ v, B v u = 0 → mirror u v = v := by
  have hn := u.property
  change (∀ v, B (r u v) (r u v) = B v v) ∧ r u u = -(u : V) ∧ ∀ v, B v u = 0 → r u v = v
  refine ⟨?_,?_,fun v e => by simp [r,e]⟩
  · intro v
    have e : B u v = B v u := s.eq _ _
    simp [r,e]
    field_simp
    ring
  · rw [r,mul_div_cancel_right₀ _ hn,two_smul]; abel

def word : List (Normal B) → (V ≃ₗ[K] V)
  | [] => LinearEquiv.refl K V
  | u :: l => (mirror u).trans (word l)

lemma preserves (s : B.IsSymm) (l : List (Normal B)) (v : V) :
    B (word l v) (word l v) = B v v := by
  induction l generalizing v with
  | nil => rfl
  | cons u l ih => exact (ih (mirror u v)).trans ((reflection s u).1 v)

/-- lin.forms.reflections-move.proof, steps 2 and 3. -/
theorem move [Invertible (2 : K)] (s : B.IsSymm) (v w : V)
    (e : B v v = B w w) (hw : B w w ≠ 0) :
    ∃ l : List (Normal B), (l.length = 1 ∨ l.length = 2) ∧ word l v = w := by
  have alt : B (v-w) (v-w) ≠ 0 ∨ B (v+w) (v+w) ≠ 0 := by
    have sum : B (v-w) (v-w) + B (v+w) (v+w) = 2*2*B w w := by
      simp [e]; ring
    by_contra! h
    rw [h.1,h.2,zero_add] at sum
    exact mul_ne_zero (mul_ne_zero (Invertible.ne_zero _) (Invertible.ne_zero _)) hw sum.symm
  have diff (x : V) (hx : B v v = B x x) (h : B (v-x) (v-x) ≠ 0) :
      mirror (B := B) ⟨v-x,h⟩ v = x := by
    have sym : B x v = B v x := s.eq _ _
    have val : 2*B v (v-x) = B (v-x) (v-x) := by simp [hx,sym]; ring
    change v - (2*B v (v-x)/B (v-x) (v-x)) • (v-x) = x
    rw [val,div_self h,one_smul,sub_sub_cancel]
  rcases alt with hm | hp
  · exact ⟨[⟨v-w,hm⟩],Or.inl rfl,diff w e hm⟩
  · rw [← sub_neg_eq_add] at hp
    let u : Normal B := ⟨v- -w,hp⟩
    let z : Normal B := ⟨w,hw⟩
    refine ⟨[u,z],Or.inr rfl,?_⟩
    change mirror z (mirror u v) = w
    rw [show mirror u v = -w from diff (-w) (by simp [e]) hp,map_neg,
      show mirror z w = -w from (reflection s z).2.1,neg_neg]


/-- lin.forms.reflections-move.proof, the reflection laws and both moving cases. -/
theorem reflectionsMove [Invertible (2 : K)] (s : B.IsSymm) :
    (∀ u : Normal B, (∀ v, B (mirror u v) (mirror u v) = B v v) ∧
      mirror u u = -(u : V) ∧ ∀ v, B v u = 0 → mirror u v = v) ∧
    (∀ v w : V, B v v = B w w → B w w ≠ 0 →
      ∃ l : List (Normal B), (l.length = 1 ∨ l.length = 2) ∧ word l v = w) :=
  ⟨reflection s, move s⟩

lemma join (l m : List (Normal B)) (x : V) :
    word (l ++ m) x = word m (word l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => exact ih (mirror u x)

lemma undo (l : List (Normal B)) (x : V) : word l.reverse (word l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    rw [List.reverse_cons,join]
    change mirror u (word l.reverse (word l (mirror u x))) = x
    rw [ih]
    exact invol u x

variable [Invertible (2 : K)]
variable {W : Type*} [AddCommGroup W] [Module K W] {C : LinearMap.BilinForm K W}

lemma polar (s : B.IsSymm) (t : C.IsSymm) (T : V ≃ₗ[K] W)
    (h : ∀ x, C (T x) (T x) = B x x) (x y : V) : C (T x) (T y) = B x y := by
  have e := h (x+y)
  simp only [map_add,LinearMap.add_apply,h,show B y x = B x y from s.eq _ _,
    show C (T y) (T x) = C (T x) (T y) from t.eq _ _] at e
  apply mul_left_cancel₀ (Invertible.ne_zero (2 : K))
  linear_combination e

abbrev perp (B : LinearMap.BilinForm K V) (x : V) := B.orthogonal (K ∙ x)

omit [Invertible (2 : K)] in
lemma mem (x y : V) : y ∈ perp B x ↔ B x y = 0 := by
  rw [perp, BilinForm.orthogonal_span_singleton_eq_toLin_ker]; rfl

lemma restrictIso (s : B.IsSymm) (t : C.IsSymm) (T : V ≃ₗ[K] W)
    (h : ∀ x, C (T x) (T x) = B x x) {x : V} {y : W} (e : T x = y) :
    (perp B x).map T.toLinearMap = perp C y := by
  subst y
  ext z
  obtain ⟨v,rfl⟩ := T.surjective z
  rw [mem,polar s t T h,← mem]
  exact ⟨by rintro ⟨u,hu,eq⟩; exact T.injective eq ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩

variable [FiniteDimensional K V]

lemma pick (s : B.IsSymm) (nd : B.Nondegenerate) (hn : finrank K V ≠ 0) :
    ∃ x, B x x ≠ 0 := by
  apply BilinForm.exists_bilinForm_self_ne_zero (B := B) _ ⟨fun x y => s.eq x y⟩
  intro z
  apply hn
  apply finrank_zero_iff.mpr
  have all (x : V) : x = 0 := nd.1 x (by intro y; rw [z]; rfl)
  exact ⟨fun x y => (all x).trans (all y).symm⟩

omit [Invertible (2 : K)] in
lemma dim {x : V} (hx : B x x ≠ 0) : finrank K (perp B x) + 1 = finrank K V := by
  have e := Submodule.finrank_add_eq_of_isCompl
    (BilinForm.isCompl_span_singleton_orthogonal hx).symm
  rw [finrank_span_singleton (show x ≠ 0 by intro h; simp [h] at hx)] at e
  exact e

/-- lin.forms.reflections-generate.proof -/
theorem generate (s : B.IsSymm) (nd : B.Nondegenerate)
    (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) :
    ∃ l : List (Normal B), l.length ≤ 2 * finrank K V ∧ word l = T := by
  generalize hn : finrank K V = n
  induction n generalizing V with
  | zero =>
    have := finrank_zero_iff.mp hn
    exact ⟨[],by simp,by ext; apply Subsingleton.elim⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := pick s nd (by omega)
    obtain ⟨l,hl,el⟩ := move s (T e) e (h e) he
    let A := T.trans (word l)
    have fix : A e = e := el
    have iso (v) : B (A v) (A v) = B v v := (preserves s l (T v)).trans (h v)
    let U := perp B e
    let D := B.restrict U
    let R := A.ofSubmodules U U (restrictIso s s A iso fix)
    have d : finrank K U = n := Nat.succ.inj ((dim he).trans hn)
    have dn : D.Nondegenerate := B.restrict_nondegenerate_orthogonal_spanSingleton nd s.isRefl he
    obtain ⟨m,hm,em⟩ := ih (B := D) ⟨fun x y => s.eq x.val y.val⟩ dn R (fun x => iso x) d
    let lift : Normal D → Normal B := fun u => ⟨u.val.val,u.property⟩
    have onU (k : List (Normal D)) (x : U) :
        word (k.map lift) x.val = (word k x).val := by
      induction k generalizing x with
      | nil => rfl
      | cons u k hk => exact hk (mirror u x)
    have onE (k : List (Normal D)) : word (k.map lift) e = e := by
      induction k with
      | nil => rfl
      | cons u k hk =>
        change word (k.map lift) (mirror (lift u) e) = _
        rw [(reflection s _).2.2 e ((mem e _).mp u.val.property),hk]
    have whole (v : V) : word (m.map lift) v = A v := by
      have hv : v ∈ (K ∙ e) ⊔ U := by
        rw [(BilinForm.isCompl_span_singleton_orthogonal he).sup_eq_top]; trivial
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
      have yy : word (m.map lift) y = A y := (onU m ⟨y,hy⟩).trans (by rw [em]; rfl)
      rw [map_add,map_smul,onE,yy,map_add,map_smul,fix]
    refine ⟨m.map lift ++ l.reverse,by simp; omega,?_⟩
    ext x
    rw [join,whole]
    exact undo l (T x)

end
end Arche.Lessons.Forms.Reflections
