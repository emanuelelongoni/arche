import Mathlib
import Arche.Lessons.Cohomology.Complex

namespace Arche.Lessons.Cohomology.Shapiro
open Arche.Lessons.Cohomology.Complex Fin
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] {n : ℕ}

variable {X : Type*}
def K (r : X → X) : {n : ℕ} → C X A (n+1) → C X A n
  | 0, _ => 0
  | _n+1, F => fun v => F (cons (v 0) (r ∘ v)) - K r (pre (v 0) F) (tail v)

lemma ks (r : X → X) (F : C X A (n+2)) (x : X) (w : T X n) :
    K r F (cons x w) = F (cons x (r ∘ cons x w)) - K r (pre x F) w := by
  rw [K]; simp

lemma ksub (r : X → X) (F J : C X A (n+1)) : K r (F-J) = K r F - K r J := by
  induction n with
  | zero => simp [K]
  | succ n ih =>
    funext v
    rw [← cons_self_tail v, Pi.sub_apply, ks, ks, ks]
    rw [show pre (v 0) (F-J) = pre (v 0) F - pre (v 0) J by rfl, ih]
    simp only [Pi.sub_apply]; abel

lemma prism (r : X → X) (F : C X A (n+1)) (v : T X (n+1)) :
    d (K r F) v + K r (d F) v = F (r ∘ v) - F v := by
  induction n with
  | zero =>
    rw [← cons_self_tail v, dz, ks, ds]
    simp [K, d, pre, show tail (r ∘ v) = tail v from Subsingleton.elim _ _]
  | succ n ih =>
    let x := v 0
    let w := tail v
    have e : pre x (d F) = F - d (pre x F) := by ext; simp [pre]
    have t : pre x (K r F) = (fun u => pre x F (cons (r x) (r ∘ u))) - K r (pre x F) := by
      funext u; simp [pre, ks, comp_cons]
    rw [← cons_self_tail v, ds, ks, ds]
    change K r F w - d (pre x (K r F)) w +
      (F (r ∘ cons x w) - d (pre x F) (r ∘ cons x w) - K r (pre x (d F)) w) = _
    rw [e, ksub, t, dsub, Pi.sub_apply, Pi.sub_apply, comp_cons, ds]
    have a := natural r (AddMonoidHom.id A) (pre (r x) (pre x F)) w
    change d (fun u => pre x F (cons (r x) (r ∘ u))) w = _ at a
    rw [a, AddMonoidHom.id_apply]
    have b := ih (pre x F) w
    change _ = _ - pre x F w
    rw [← eq_sub_iff_add_eq.mp b]; abel

lemma knat (r u : X → X) (p : A →+ A) (c : Function.Commute r u)
    (F : C X A (n+1)) (w : T X n) :
    K r (fun v => p (F (u ∘ v))) w = p (K r F (u ∘ w)) := by
  induction n with
  | zero => simp [K]
  | succ n ih =>
    rw [← cons_self_tail w, ks, comp_cons u (w 0), comp_cons u (w 0), ks, map_sub, ← ih (pre (u (w 0)) F)]
    have t : u ∘ (r ∘ cons (w 0) (tail w)) = r ∘ cons (u (w 0)) (u ∘ tail w) := by
      rw [← comp_cons]; exact funext fun i => (c _).symm
    rw [t]
    congr 2; funext v; simp [pre, comp_cons]


variable (H : Subgroup G)
open scoped Classical
def rep (q : G ⧸ H) : G := if q = (1 : G) then 1 else q.out
lemma rep_eq (q : G ⧸ H) : (↑(rep H q) : G ⧸ H) = q := by
  unfold rep; split
  · exact Eq.symm ‹_›
  · exact QuotientGroup.out_eq' q

def rho (g : G) : H :=
  ⟨g * rep H (g⁻¹ : G), by
    have e := (QuotientGroup.eq.mp (rep_eq H ((g⁻¹ : G) : G ⧸ H)).symm)
    simpa using e⟩

lemma retract (h : H) : rho H h = h := by
  have t : ((↑h : G)⁻¹ : G) ∈ H := H.inv_mem h.property
  have e : (((↑h : G)⁻¹ : G) : G ⧸ H) = (1 : G) :=
    QuotientGroup.eq.mpr (by simp)
  apply Subtype.ext; simp [rho, rep, e]

lemma commute (h : H) (g : G) : rho H (h*g) = h * rho H g := by
  apply Subtype.ext
  simp only [rho, mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property),
    Subgroup.coe_mul, mul_assoc]

variable [DistribMulAction H A]
def equivH (F : C G A n) := ∀ (h : H) v, F ((h.val * ·) ∘ v) = h • F v

/-- grp.cohomology.shapiro.proof (a). The two composites on representatives. -/
theorem restriction (F : C G A (n+1)) (hF : equivH H F) (z : d F = 0) :
    (∀ h : H, rho H h = h) ∧
    ∃ J : C G A n, equivH H J ∧ (n = 0 → J = 0) ∧
      d J = (fun v => F ((fun x => (rho H x : G)) ∘ v)) - F := by
  let r := fun x => (rho H x : G)
  refine ⟨retract H, K r F, ?_, ?_, ?_⟩
  · intro h w
    have c : Function.Commute r (h.val * ·) := fun x => congrArg Subtype.val (commute H h x)
    let p : A →+ A := ⟨⟨(h⁻¹ • ·), smul_zero _⟩, smul_add _⟩
    have e := knat r _ p c F w
    have t : (fun v => p (F ((h.val * ·) ∘ v))) = F := by
      funext v; change h⁻¹ • F ((h.val * ·) ∘ v) = F v; rw [hF, inv_smul_smul]
    rw [t] at e
    exact (inv_smul_eq_iff.mp (show h⁻¹ • K r F ((h.val * ·) ∘ w) = K r F w from e.symm))
  · rintro rfl; rfl
  · funext v
    have e := prism r F v
    have t : K r (0 : C G A (n+2)) = 0 := by simpa using ksub r (d F) (d F)
    rw [z, t, Pi.zero_apply, add_zero] at e
    exact e

def coind (P : G → C G A n) :=
  (∀ (h : H) x, P (h*x) = h • P x) ∧
  ∀ x g v, P x ((g * ·) ∘ v) = P (x*g) v

def extend (F : C G A n) : G → C G A n := fun x v => F ((x * ·) ∘ v)

/-- grp.cohomology.shapiro.proof (b), curried with the evaluation variable first. -/
theorem evaluation :
    (∀ P : G → C G A n, coind H P → equivH H (P 1) ∧ extend (P 1) = P) ∧
    (∀ F : C G A n, equivH H F → coind H (extend F) ∧ extend F 1 = F ∧
      ∀ x, d (extend F x) = extend (d F) x) := by
  constructor
  · intro P h
    constructor
    · intro a v
      rw [h.2, one_mul, ← mul_one (a : G), h.1]
      rfl
    · funext x v; unfold extend; rw [h.2, one_mul]
  · intro F h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro a x; funext v
      change F _ = a • F _
      rw [← h]
      simp [Function.comp_def, mul_assoc]
    · intro x g v; simp [extend, Function.comp_def, mul_assoc]
    · funext v; simp [extend, Function.comp_def]
    · intro x; funext v; exact natural (x * ·) (AddMonoidHom.id A) F v

lemma constantD (a : A) (v : T X (n+1)) :
    d (fun _ => a) v = if n % 2 = 0 then a else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← cons_self_tail v, ds]
    change a - d (fun _ => a) (tail v) = _
    rw [ih]
    split_ifs <;> first | omega | simp

-- The trivial subgroup imposes no equivariance condition.
lemma trivial (F : C G A (n+2)) (z : d F = 0) : ∃ J : C G A (n+1), d J = F := by
  let r : G → G := fun _ => 1
  let a := F (fun _ => 1)
  have e : d (K r F) = (fun _ => a) - F := by
    funext v
    have t := prism r F v
    have u : K r (0 : C G A (n+3)) = 0 := by simpa using ksub r (d F) (d F)
    rw [z,u, Pi.zero_apply, add_zero] at t
    exact t
  have b : d (fun _ : T G (n+1) => a) = (fun _ => a) := by
    funext v
    rw [constantD]
    split
    · rfl
    · have h := natural r (AddMonoidHom.id A) F (fun _ => 1)
      change d (fun _ : T G (n+2) => a) (fun _ => 1) = d F _ at h
      rw [constantD, ite_eq_left (by omega), z] at h
      exact h.symm
  refine ⟨(fun _ => a) - K r F, ?_⟩
  rw [dsub,b,e,sub_sub_cancel]

/-- grp.cohomology.shapiro.proof (c), all functions with right translation. -/
theorem acyclic (P : G → C G A (n+2))
    (h : ∀ x g v, P x ((g * ·) ∘ v) = P (x*g) v) (z : ∀ x, d (P x) = 0) :
    ∃ Q : G → C G A (n+1), (∀ x g v, Q x ((g * ·) ∘ v) = Q (x*g) v) ∧
      ∀ x, d (Q x) = P x := by
  obtain ⟨J,e⟩ := trivial _ (z 1)
  refine ⟨extend J, ?_, ?_⟩
  · intro x g v; simp [extend, Function.comp_def, mul_assoc]
  · intro x; funext v
    have t := natural (x * ·) (AddMonoidHom.id A) J v
    rw [e, h, one_mul] at t
    exact t

def pull {Y : Type*} (u : Y → X) (F : C X A n) : C Y A n :=
  fun v => F (u ∘ v)

lemma chain {Y : Type*} (u : Y → X) (F : C X A n) :
    d (pull u F) = pull u (d F) := by
  funext v; exact natural u (AddMonoidHom.id A) F v

/-- grp.cohomology.shapiro.proof (a), the two cochain maps and the strict composite. -/
theorem inverseMaps :
    (∀ F : C G A n, equivH H F → pull H.subtype F ∈ E H A n) ∧
    (∀ J ∈ E H A n, pull (rho H) J ∈ {F | equivH H F} ∧
      pull H.subtype (pull (rho H) J) = J) ∧
    (∀ F : C G A n, d (pull H.subtype F) = pull H.subtype (d F)) ∧
    (∀ J : C H A n, d (pull (rho H) J) = pull (rho H) (d J)) := by
  refine ⟨?_,?_,chain _,chain _⟩
  · intro F e h v
    exact e h (H.subtype ∘ v)
  · intro J j
    constructor
    · intro h v
      unfold pull; rw [← j]; simp [Function.comp_def, commute]
    · funext v; simp [pull, Function.comp_def, retract]

/-- grp.cohomology.shapiro.proof, collected representative statements. -/
theorem certificate :
    ((∀ F : C G A n, equivH H F → pull H.subtype F ∈ E H A n) ∧
    (∀ J ∈ E H A n, pull (rho H) J ∈ {F | equivH H F} ∧
      pull H.subtype (pull (rho H) J) = J) ∧
    (∀ F : C G A n, d (pull H.subtype F) = pull H.subtype (d F)) ∧
    (∀ J : C H A n, d (pull (rho H) J) = pull (rho H) (d J))) ∧
    (∀ (F : C G A (n+1)) (_hF : equivH H F) (_z : d F = 0),
      (∀ h : H, rho H h = h) ∧
    ∃ J : C G A n, equivH H J ∧ (n = 0 → J = 0) ∧
      d J = (fun v => F ((fun x => (rho H x : G)) ∘ v)) - F) ∧
    ((∀ P : G → C G A n, coind H P → equivH H (P 1) ∧ extend (P 1) = P) ∧
    (∀ F : C G A n, equivH H F → coind H (extend F) ∧ extend F 1 = F ∧
      ∀ x, d (extend F x) = extend (d F) x)) ∧
    (∀ (P : G → C G A (n+2))
    (_h : ∀ x g v, P x ((g * ·) ∘ v) = P (x*g) v) (_z : ∀ x, d (P x) = 0),
      ∃ Q : G → C G A (n+1), (∀ x g v, Q x ((g * ·) ∘ v) = Q (x*g) v) ∧
      ∀ x, d (Q x) = P x) :=
  ⟨inverseMaps H, restriction H, evaluation H, acyclic⟩

