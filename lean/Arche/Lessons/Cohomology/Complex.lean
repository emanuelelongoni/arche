import Mathlib

namespace Arche.Lessons.Cohomology.Complex
open Fin
variable {X Y G A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

abbrev T (X : Type*) (n : ℕ) := Fin n → X
abbrev C (X A : Type*) (n : ℕ) := T X n → A
abbrev pre (x : X) (F : C X A (n+1)) : C X A n := fun v => F (cons x v)

-- Split off deletion zero. All subsequent signs reverse.
def d : {n : ℕ} → C X A n → C X A (n+1)
  | 0, F => fun v => F (tail v)
  | _n+1, F => fun v => F (tail v) - d (pre (v 0) F) (tail v)

@[simp] lemma dz (F : C X A 0) (x : X) (v : T X 0) :
    d F (cons x v) = F v := by simp [d]
@[simp] lemma ds (F : C X A (n+1)) (x : X) (v : T X (n+1)) :
    d F (cons x v) = F v - d (pre x F) v := by rw [d]; simp

lemma natural (u : Y → X) (p : A →+ B) (F : C X A n) (v : T Y (n+1)) :
    d (fun w => p (F (u ∘ w))) v = p (d F (u ∘ v)) := by
  obtain ⟨⟨x,w⟩, rfl⟩ := (consEquiv (fun _ : Fin (n+1) => Y)).surjective v
  change d _ (cons x w) = p (d F (u ∘ cons x w))
  induction n generalizing x with
  | zero => simp [comp_cons]
  | succ n ih =>
    rw [comp_cons, ds, ds, map_sub]
    have h := ih (pre (u x) F) (w 0) (tail w)
    simp only [cons_self_tail] at h
    rw [← h]; congr 2; funext z; simp [pre, comp_cons]

lemma dsub (F J : C X A n) : d (F-J) = d F - d J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [Pi.sub_apply, d]
    change _ - d (pre (v 0) F - pre (v 0) J) _ = _ - (_ : A)
    rw [ih]
    simp only [Pi.sub_apply]
    abel

lemma d0 : d (0 : C X A n) = 0 := by
  simpa using dsub (0 : C X A n) 0

lemma dd (F : C X A n) : d (d F) = 0 := by
  induction n with
  | zero =>
    funext v; rw [← cons_self_tail v, ds]
    have h : pre (v 0) (d F) = F := by ext; simp [pre]
    rw [h, sub_self]; rfl
  | succ n ih =>
    funext v; rw [← cons_self_tail v, ds]
    have h : pre (v 0) (d F) = F - d (pre (v 0) F) := by ext; simp [pre]
    rw [h, dsub, ih (pre (v 0) F), sub_zero, sub_self]; rfl

variable [Group G] [DistribMulAction G A]
def E (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A]
    (n : ℕ) : AddSubgroup (C G A n) where
  carrier := {F | ∀ (g : G) v, F ((g * ·) ∘ v) = g • F v}
  zero_mem' := by intro g v; simp
  add_mem' := by intro f j hf hj g v; simp [hf g v, hj g v, smul_add]
  neg_mem' := by intro f hf g v; simp [hf g v]

lemma stable {F : C G A n} (h : F ∈ E G A n) : d F ∈ E G A (n+1) := by
  intro g v
  have e := natural (g * ·) (show A →+ A from ⟨⟨(g⁻¹ • ·), smul_zero _⟩, smul_add _⟩) F v
  have t : (fun w => g⁻¹ • F ((g * ·) ∘ w)) = F := by ext; rw [h, inv_smul_smul]
  change d (fun w => g⁻¹ • F ((g * ·) ∘ w)) v = g⁻¹ • _ at e
  rw [t] at e
  rw [e, smul_inv_smul]

def path : {n : ℕ} → G → T G n → T G (n+1)
  | 0, x, v => cons x v
  | _n+1, x, v => cons x (path (x * v 0) (tail v))
def diff : {n : ℕ} → T G (n+1) → T G n
  | 0, _ => elim0
  | _n+1, v => cons ((v 0)⁻¹ * v 1) (diff (tail v))

@[simp] lemma headPath (x : G) (v : T G n) : path x v 0 = x := by cases n <;> simp [path]
lemma dp (x : G) (v : T G n) : diff (path x v) = v := by
  induction n generalizing x with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [path, diff, tail_cons, ih]
    rw [show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl, cons_succ, headPath, cons_zero, inv_mul_cancel_left, cons_self_tail]

lemma pd (g : G) (v : T G (n+1)) : path (g * v 0) (diff v) = (g * ·) ∘ v := by
  induction n with
  | zero =>
    ext i; fin_cases i; simp [path]
  | succ n ih =>
    rw [diff, path, tail_cons, cons_zero, ← mul_assoc, mul_inv_cancel_right]
    rw [show v 1 = tail v 0 from rfl]
    rw [ih, ← comp_cons, cons_self_tail]

def iso : E G A (n+1) ≃+ C G A n where
  toFun F := fun v => F.val (path 1 v)
  invFun f := ⟨fun v => v 0 • f (diff v), by
    intro g v
    have e : diff ((g * ·) ∘ v) = diff v := by rw [← pd g v, dp]
    simp [e, mul_smul]⟩
  left_inv F := by
    apply Subtype.ext; funext v
    change v 0 • F.val (path 1 (diff v)) = _
    rw [← inv_mul_cancel (v 0), pd, F.property, smul_inv_smul]
  right_inv f := by funext v; simp [dp]
  map_add' := by intros; rfl

-- Alternately merge the next pair and finally discard the last step.
def rest : {n : ℕ} → C G A n → G → T G n → A
  | 0, f, _, v => f v
  | _n+1, f, x, v => f (cons (x * v 0) (tail v)) - rest (pre x f) (v 0) (tail v)

omit [DistribMulAction G A] in
lemma merges (J : C G A n) (f : C G A n) (a : G)
    (h : ∀ v, J v = f (diff (cons a v))) (x : G) (v : T G n) :
    d J (path (a*x) v) = rest f x v := by
  induction n generalizing a x with
  | zero =>
    rw [path, dz, h, rest, Subsingleton.elim (diff _) v]
  | succ n ih =>
    rw [path, ds, rest, h, mul_assoc]
    have e (b : G) (w : T G n) : diff (cons a (path (a*b) w)) = cons b w := by
      rw [diff, tail_cons, dp, cons_zero, show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl,
        cons_succ, headPath, inv_mul_cancel_left]
    rw [e]
    congr 1
    rw [← mul_assoc]
    apply ih (pre (a*x) J) (pre x f) (a*x)
    intro w
    unfold pre
    rw [h, diff, tail_cons, cons_zero, show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl,
      cons_succ, cons_zero, inv_mul_cancel_left]

def D (f : C G A n) : C G A (n+1) :=
  fun v => v 0 • f (tail v) - rest f (v 0) (tail v)

lemma intertwine (F : E G A (n+1)) :
    iso (⟨d F.val, stable F.property⟩ : E G A (n+2)) = D (iso F) := by
  funext v
  change d F.val (path 1 v) = _
  rw [path, ds, D, merges (pre 1 F.val) (iso F) 1]
  · have e := congrFun (congrArg Subtype.val (iso.symm_apply_apply F)) (path (1*v 0) (tail v))
    change path (1*v 0) (tail v) 0 • iso F (diff _) = F.val _ at e
    rw [← e, headPath, dp, one_mul]
  · intro w
    have e := congrFun (congrArg Subtype.val (iso.symm_apply_apply F)) (cons 1 w)
    change (cons 1 w : T G (n+1)) 0 • iso F (diff _) = F.val _ at e
    rw [cons_zero, one_smul] at e
    exact e.symm

/-- grp.cohomology.complex.proof -/
theorem complex : ∃ e : E G A (n+1) ≃+ C G A n,
    (∀ F, iso (⟨d F.val, stable F.property⟩ : E G A (n+2)) = D (e F)) ∧
    ∀ f : C G A n, D (D f) = 0 := by
  refine ⟨iso, intertwine, ?_⟩
  intro f
  obtain ⟨F,rfl⟩ := iso.surjective f
  rw [← intertwine, ← intertwine]
  apply map_eq_zero_iff _ iso.injective |>.mpr
  exact Subtype.ext (dd F.val)

end Arche.Lessons.Cohomology.Complex
