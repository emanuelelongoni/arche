import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Tactic

/-! The five terms of low degree, with cochains written out. `H1 G A` and `H2 G A` are all
cocycles modulo all coboundaries, without normalisation. -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.LowDegree.FiveTerm
noncomputable section

section Cochains
variable (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A]

variable {G A} in
/-- `dF(g,h) = F(g) + gF(h) - F(gh)`. -/
def d (F : G → A) (g h : G) : A := F g + g • F h - F (g * h)

variable {G A} in
lemma d_add (F J : G → A) : d (F + J) = d F + d J := by
  funext g h
  simp only [d, Pi.add_apply, smul_add]
  abel
variable {G A} in
lemma d_neg (F : G → A) : d (-F) = -d F := by
  funext g h
  simp only [d, Pi.neg_apply, smul_neg]
  abel

def Z1 : AddSubgroup (G → A) where
  carrier := {F | ∀ g h, F (g * h) = F g + g • F h}
  zero_mem' := by simp
  add_mem' := by
    intro F J hF hJ g h
    simp only [Pi.add_apply, smul_add, hF g h, hJ g h]
    abel
  neg_mem' := by
    intro F hF g h
    simp only [Pi.neg_apply, smul_neg, hF g h]
    abel

def B1 : AddSubgroup (Z1 G A) where
  carrier := {F | ∃ a : A, ∀ g, F.1 g = g • a - a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro F J ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun g => ?_⟩
    change F.1 g + J.1 g = _
    rw [ha, hb, smul_add]
    abel
  neg_mem' := by
    rintro F ⟨a, ha⟩
    refine ⟨-a, fun g => ?_⟩
    change -F.1 g = _
    rw [ha, smul_neg]
    abel

def Z2 : AddSubgroup (G → G → A) where
  carrier := {c | ∀ x y z, x • c y z - c (x * y) z + c x (y * z) - c x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro c e hc he x y z
    have := congrArg₂ (· + ·) (hc x y z) (he x y z)
    simp only [add_zero] at this
    rw [← this]
    simp only [Pi.add_apply, smul_add]
    abel
  neg_mem' := by
    intro c hc x y z
    have := congrArg (- ·) (hc x y z)
    simp only [neg_zero] at this
    rw [← this]
    simp only [Pi.neg_apply, smul_neg]
    abel

variable {G A} in
/-- The rule `dd = 0`. -/
lemma dd (F : G → A) : d F ∈ Z2 G A := by
  intro x y z
  simp only [d, smul_add, smul_sub, mul_smul, mul_assoc]
  abel

def B2 : AddSubgroup (Z2 G A) where
  carrier := {c | ∃ F : G → A, c.1 = d F}
  zero_mem' := ⟨0, by funext g h; simp [d]⟩
  add_mem' := by
    rintro c e ⟨F, hF⟩ ⟨J, hJ⟩
    exact ⟨F + J, by rw [d_add, ← hF, ← hJ]; rfl⟩
  neg_mem' := by
    rintro c ⟨F, hF⟩
    exact ⟨-F, by rw [d_neg, ← hF]; rfl⟩

abbrev H1 := Z1 G A ⧸ B1 G A
abbrev H2 := Z2 G A ⧸ B2 G A

variable {G A} in
lemma Z1.one (F : Z1 G A) : F.1 1 = 0 := by simpa using F.2 1 1
variable {G A} in
lemma Z1.d (F : Z1 G A) : d F.1 = 0 := by
  funext g h
  change F.1 g + g • F.1 h - F.1 (g * h) = 0
  rw [F.2, sub_self]
variable {G A} in
lemma ofd {F : G → A} (h : FiveTerm.d F = 0) : F ∈ Z1 G A := fun x y =>
  (sub_eq_zero.mp (congrFun (congrFun h x) y)).symm
end Cochains

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
  (N : Subgroup G) [N.Normal]

/-! The two actions of the quotient. -/

variable (A) in
/-- The fixed points `A^N`. -/
def Inv : AddSubgroup A where
  carrier := {a | ∀ n ∈ N, n • a = a}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb n hn; rw [smul_add, ha n hn, hb n hn]
  neg_mem' := by intro a ha n hn; rw [smul_neg, ha n hn]

variable (A) in
/-- `G` acts on `A^N` since `N` is normal. -/
def onInv : G →* AddMonoid.End (Inv A N) where
  toFun g :=
    { toFun := fun a => ⟨g • a.1, fun n hn => by
        have := a.2 (g⁻¹ * n * g) (by simpa using ‹N.Normal›.conj_mem n hn g⁻¹)
        rw [← mul_smul, show n * g = g * (g⁻¹ * n * g) by group, mul_smul, this]⟩
      map_zero' := Subtype.ext (smul_zero g)
      map_add' := fun a b => Subtype.ext (smul_add g a.1 b.1) }
  map_one' := by ext a; exact one_smul G a.1
  map_mul' g h := by ext a; exact mul_smul g h a.1

/-- `A^N` is a module of `Q = G/N`. -/
instance : DistribMulAction (G ⧸ N) (Inv A N) :=
  DistribMulAction.compHom _ (QuotientGroup.lift N (onInv A N) (fun n hn => by
    ext a; exact a.2 n hn))

lemma smul_mk (g : G) (a : Inv A N) : (((g : G ⧸ N) • a : Inv A N) : A) = g • a.1 := rfl

/-- The element `g⁻¹ n g` of `N`. -/
def cj (g : G) (n : N) : N := ⟨g⁻¹ * n * g, by simpa using ‹N.Normal›.conj_mem n n.2 g⁻¹⟩

/-- The rule `(g * f)(n) = g f(g⁻¹ n g)` on cocycles. -/
def star (g : G) : Z1 N A →+ Z1 N A where
  toFun f := ⟨fun n => g • f.1 (cj N g n), fun n m => by
    change g • f.1 (cj N g (n * m)) = _
    rw [show cj N g (n * m) = cj N g n * cj N g m from Subtype.ext (by simp [cj, mul_assoc]),
      f.2, smul_add]
    change g • f.1 (cj N g n) + g • ((g⁻¹ * n * g : G) • f.1 (cj N g m)) =
      g • f.1 (cj N g n) + (n : G) • (g • f.1 (cj N g m))
    rw [← mul_smul, ← mul_smul, show g * (g⁻¹ * n * g) = (n : G) * g by group]⟩
  map_zero' := Subtype.ext (funext fun _ => smul_zero g)
  map_add' f f' := Subtype.ext (funext fun _ => smul_add g _ _)

/-- A coboundary goes to a coboundary. -/
lemma star_B (g : G) : B1 N A ≤ (B1 N A).comap (star N g) := by
  rintro f ⟨a, ha⟩
  refine ⟨g • a, fun n => ?_⟩
  change g • f.1 (cj N g n) = (n : G) • g • a - g • a
  rw [ha, smul_sub]
  change g • ((g⁻¹ * n * g : G) • a) - _ = _
  rw [← mul_smul, ← mul_smul, show g * (g⁻¹ * n * g) = (n : G) * g by group]

variable (A) in
def onH : G →* AddMonoid.End (H1 N A) where
  toFun g := QuotientAddGroup.map _ _ (star N g) (star_B N g)
  map_one' := by
    apply QuotientAddGroup.addMonoidHom_ext
    ext f
    refine congrArg (QuotientAddGroup.mk (s := B1 N A)) (Subtype.ext (funext fun n => ?_))
    change (1 : G) • f.1 (cj N 1 n) = f.1 n
    rw [one_smul, show cj N 1 n = n from Subtype.ext (by simp [cj])]
  map_mul' g h := by
    apply QuotientAddGroup.addMonoidHom_ext
    ext f
    refine congrArg (QuotientAddGroup.mk (s := B1 N A)) (Subtype.ext (funext fun n => ?_))
    change (g * h) • f.1 (cj N (g * h) n) = g • h • f.1 (cj N h (cj N g n))
    rw [mul_smul, show cj N (g * h) n = cj N h (cj N g n) from
      Subtype.ext (by simp [cj, mul_assoc])]

/-- The normal subgroup itself acts trivially on classes: `m * f - f` is the coboundary of
`f(m)`. -/
lemma onH_N (m : G) (hm : m ∈ N) : onH A N m = 1 := by
  apply QuotientAddGroup.addMonoidHom_ext
  ext f
  refine Eq.symm (QuotientAddGroup.eq.mpr ⟨f.1 ⟨m, hm⟩, fun n => ?_⟩)
  let m' : N := ⟨m, hm⟩
  change -f.1 n + m • f.1 (cj N m n) = (n : G) • f.1 m' - f.1 m'
  have e : f.1 (m' * cj N m n) = f.1 (n * m') :=
    congrArg f.1 (Subtype.ext (show m * (m⁻¹ * n * m) = (n : G) * m by group))
  rw [f.2, f.2] at e
  change f.1 m' + m • f.1 _ = f.1 n + (n : G) • f.1 m' at e
  rw [eq_sub_iff_add_eq, add_assoc, add_comm _ (f.1 m'), e, neg_add_cancel_left]

/-- `Q` acts on `H¹(N, A)`. -/
instance : DistribMulAction (G ⧸ N) (H1 N A) :=
  DistribMulAction.compHom _ (QuotientGroup.lift N (onH A N) (onH_N N))

lemma smul_class (g : G) (f : Z1 N A) :
    (g : G ⧸ N) • (QuotientAddGroup.mk f : H1 N A) = QuotientAddGroup.mk (star N g f) := rfl

variable (A) in
/-- `H¹(N, A)^Q`. -/
def Fixed : AddSubgroup (H1 N A) where
  carrier := {x | ∀ q : G ⧸ N, q • x = x}
  zero_mem' := by intro q; exact smul_zero q
  add_mem' := by intro x y hx hy q; rw [smul_add, hx q, hy q]
  neg_mem' := by intro x hx q; rw [smul_neg, hx q]

/-! Adapted functions. -/

variable (A) in
/-- The adapted functions; `dF(g,h) = 0` if `g` or `h` lies in `N`. -/
def Ad : AddSubgroup (G → A) where
  carrier := {F | ∀ n ∈ N, ∀ g, F (n * g) = F n + n • F g ∧ F (g * n) = F g + g • F n}
  zero_mem' := by intro n _ g; simp
  add_mem' := by
    intro F J hF hJ n hn g
    simp only [Pi.add_apply, smul_add, (hF n hn g).1, (hF n hn g).2, (hJ n hn g).1, (hJ n hn g).2]
    constructor <;> abel
  neg_mem' := by
    intro F hF n hn g
    simp only [Pi.neg_apply, smul_neg, (hF n hn g).1, (hF n hn g).2]
    constructor <;> abel

variable {N}

lemma ad_iff (F : G → A) : F ∈ Ad A N ↔ ∀ n ∈ N, ∀ g, d F n g = 0 ∧ d F g n = 0 := by
  refine forall₃_congr fun n _ g => and_congr ?_ ?_ <;>
  · rw [d, sub_eq_zero, eq_comm]

lemma cocycle_ad (F : Z1 G A) : F.1 ∈ Ad A N := fun _ _ _ => ⟨F.2 _ _, F.2 _ _⟩

/-- Step 1, second argument. -/
lemma second (F : Ad A N) (g h : G) {n : G} (hn : n ∈ N) : d F.1 g (h * n) = d F.1 g h := by
  simp only [d]
  rw [(F.2 n hn h).2, ← mul_assoc, (F.2 n hn (g * h)).2, smul_add, mul_smul]
  abel

/-- Step 1, first argument, with `n₁ = h⁻¹nh`. -/
lemma first (F : Ad A N) (g h : G) {n : G} (hn : n ∈ N) : d F.1 (g * n) h = d F.1 g h := by
  have hn1 : h⁻¹ * n * h ∈ N := by simpa using ‹N.Normal›.conj_mem n hn h⁻¹
  have swap : F.1 n + n • F.1 h = F.1 h + h • F.1 (h⁻¹ * n * h) := by
    rw [← (F.2 n hn h).1, ← (F.2 _ hn1 h).2, show h * (h⁻¹ * n * h) = n * h by group]
  simp only [d]
  rw [(F.2 n hn g).2, mul_smul, add_assoc, ← smul_add, swap,
    show g * n * h = g * h * (h⁻¹ * n * h) by group, (F.2 _ hn1 (g * h)).2, smul_add, mul_smul]
  abel

/-- Step 1, the values. -/
lemma values (F : Ad A N) (g h : G) : d F.1 g h ∈ Inv A N := by
  intro n hn
  have left : d F.1 (n * g) h = n • d F.1 g h := by
    simp only [d]
    rw [(F.2 n hn g).1, mul_assoc, (F.2 n hn (g * h)).1, mul_smul, smul_sub, smul_add]
    abel
  have hn1 : g⁻¹ * n * g ∈ N := by simpa using ‹N.Normal›.conj_mem n hn g⁻¹
  rw [← left, show n * g = g * (g⁻¹ * n * g) by group, first F g h hn1]

lemma out (g : G) : ∃ n ∈ N, (g : G ⧸ N).out = g * n := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  exact ⟨n, n.2, hn⟩

/-- Step 1. The coboundary of an adapted function as a cocycle on `Q` with values in `A^N`. -/
def desc (F : Ad A N) : Z2 (G ⧸ N) (Inv A N) :=
  ⟨fun x y => ⟨d F.1 x.out y.out, values F _ _⟩, by
    have read (g h : G) : d F.1 (g : G ⧸ N).out (h : G ⧸ N).out = d F.1 g h := by
      obtain ⟨n, hn, e⟩ := out (N := N) g
      obtain ⟨m, hm, e'⟩ := out (N := N) h
      rw [e, e', second F _ _ hm, first F _ _ hn]
    intro x y z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective z
    apply Subtype.ext
    change g • d F.1 _ _ - d F.1 ((g * h : G) : G ⧸ N).out _ +
      d F.1 _ ((h * k : G) : G ⧸ N).out - d F.1 _ _ = 0
    simp only [read]
    exact dd F.1 g h k⟩

lemma desc_mk (F : Ad A N) (g h : G) : ((desc F).1 g h : A) = d F.1 g h := by
  obtain ⟨n, hn, e⟩ := out (N := N) g
  obtain ⟨m, hm, e'⟩ := out (N := N) h
  change d F.1 (g : G ⧸ N).out (h : G ⧸ N).out = _
  rw [e, e', second F _ _ hm, first F _ _ hn]

/-- The restriction of an adapted function is a cocycle. -/
def rest (F : Ad A N) : Z1 N A := ⟨fun n => F.1 n, fun n m => (F.2 n n.2 m).1⟩

/-- Step 2, first half. The class of the restriction is fixed. -/
lemma fixed (F : Ad A N) : (QuotientAddGroup.mk (rest F) : H1 N A) ∈ Fixed A N := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change _ • _ = _
  rw [smul_class]
  refine Eq.symm (QuotientAddGroup.eq.mpr ⟨F.1 g, fun n => ?_⟩)
  change -F.1 n + g • F.1 (g⁻¹ * n * g) = (n : G) • F.1 g - F.1 g
  have e : F.1 (n * g) = F.1 (g * (cj N g n : G)) := by
    rw [show (n : G) * g = g * (cj N g n : G) by change _ = g * (g⁻¹ * n * g); group]
  rw [(F.2 n n.2 g).1, (F.2 _ (cj N g n).2 g).2] at e
  change _ = F.1 g + g • F.1 (g⁻¹ * n * g) at e
  rw [eq_sub_iff_add_eq, add_assoc, add_comm _ (F.1 g), ← e, neg_add_cancel_left]

/-- Step 2, second half. A cocycle with a fixed class has an adapted extension,
`F(ns) = f(n) + n a_s` for representatives `s`. -/
lemma extend (f : Z1 N A) (h : (QuotientAddGroup.mk f : H1 N A) ∈ Fixed A N) :
    ∃ F : Ad A N, rest F = f := by
  classical
  let S (q : G ⧸ N) : G := if q = 1 then 1 else q.out
  have hS (q : G ⧸ N) : (S q : G ⧸ N) = q := by
    by_cases e : q = 1
    · simp [S, e]
    · simp [S, e]
  have ex (q : G ⧸ N) : ∃ a : A, (q = 1 → a = 0) ∧
      ∀ n : N, S q • f.1 (cj N (S q) n) = f.1 n + (n : G) • a - a := by
    by_cases e : q = 1
    · refine ⟨0, fun _ => rfl, fun n => ?_⟩
      have : S q = 1 := ite_eq_left e
      rw [this, one_smul, smul_zero, add_zero, sub_zero]
      exact congrArg f.1 (Subtype.ext (by simp [cj]))
    · have := h (S q : G ⧸ N)
      rw [smul_class, eq_comm, QuotientAddGroup.eq] at this
      obtain ⟨a, ha⟩ := this
      refine ⟨a, fun h => absurd h e, fun n => ?_⟩
      have := ha n
      change -f.1 n + S q • f.1 (cj N (S q) n) = (n : G) • a - a at this
      rw [add_sub_assoc, ← this, add_neg_cancel_left]
  choose a a1 ha using ex
  have part (g : G) : g * (S g)⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hS,
      mul_inv_cancel]
  let F (g : G) : A := f.1 ⟨_, part g⟩ + (g * (S g)⁻¹) • a g
  have val (n : N) (q : G ⧸ N) : F (n * S q) = f.1 n + (n : G) • a q := by
    have e : ((n * S q : G) : G ⧸ N) = q := by
      rw [QuotientGroup.mk_mul, hS, (QuotientGroup.eq_one_iff _).mpr n.2, one_mul]
    have e2 : (n * S q : G) * (S ((n * S q : G) : G ⧸ N))⁻¹ = n := by
      rw [e, mul_inv_cancel_right]
    change f.1 ⟨_, _⟩ + _ • a ((n * S q : G) : G ⧸ N) = _
    rw [show (⟨_, part (n * S q)⟩ : N) = n from Subtype.ext e2, e2, e]
  have S1 : S 1 = 1 := ite_eq_left rfl
  have restr (n : N) : F n = f.1 n := by
    have := val n 1
    rwa [S1, mul_one, a1 1 rfl, smul_zero, add_zero] at this
  have shape (g : G) : ∃ (m : N) (q : G ⧸ N), g = m * S q :=
    ⟨⟨_, part g⟩, g, (inv_mul_cancel_right g _).symm⟩
  refine ⟨⟨F, ?_⟩, Subtype.ext (funext restr)⟩
  intro n hn g
  obtain ⟨m, q, rfl⟩ := shape g
  constructor
  · have := val (⟨n, hn⟩ * m) q
    rw [f.2] at this
    rw [← mul_assoc]
    refine this.trans ?_
    rw [val, show F n = f.1 ⟨n, hn⟩ from restr ⟨n, hn⟩, smul_add, ← mul_smul, add_assoc]
    rfl
  · -- `n' = s n s⁻¹`
    let n' : N := ⟨S q * n * (S q)⁻¹, ‹N.Normal›.conj_mem n hn _⟩
    have move : (m * S q : G) * n = (m * n' : N) * S q := by
      change _ = m * (S q * n * (S q)⁻¹) * S q
      group
    have back : cj N (S q) n' = ⟨n, hn⟩ := Subtype.ext (by simp [cj, n', mul_assoc])
    have choice := ha q n'
    rw [back] at choice
    rw [move, val, val, f.2, show F n = f.1 ⟨n, hn⟩ from restr ⟨n, hn⟩]
    change f.1 m + (m : G) • f.1 n' + ((m : G) * (n' : G)) • a q = _
    rw [mul_smul, add_assoc, ← smul_add, ← sub_add_cancel (f.1 n' + (n' : G) • a q) (a q),
      ← choice, smul_add, ← mul_smul]
    abel

/-- Steps 3 and 4. An adapted function that vanishes on `N` is a function on `Q` with values
in `A^N`. -/
lemma drop (E : Ad A N) (h : ∀ n ∈ N, E.1 n = 0) :
    ∃ K : G ⧸ N → Inv A N, ∀ g : G, (K g : A) = E.1 g := by
  have right (g : G) {n : G} (hn : n ∈ N) : E.1 (g * n) = E.1 g := by
    rw [(E.2 n hn g).2, h n hn, smul_zero, add_zero]
  have inv (g : G) : E.1 g ∈ Inv A N := by
    intro n hn
    have l : E.1 (n * g) = n • E.1 g := by rw [(E.2 n hn g).1, h n hn, zero_add]
    rw [← l, show n * g = g * (g⁻¹ * n * g) by group]
    exact right g (by simpa using ‹N.Normal›.conj_mem n hn g⁻¹)
  refine ⟨fun q => ⟨E.1 q.out, inv _⟩, fun g => ?_⟩
  obtain ⟨n, hn, e⟩ := out (N := N) g
  change E.1 (g : G ⧸ N).out = _
  rw [e, right g hn]

/-- A function on `Q` with values in `A^N`, read as a function on `G`. -/
def pull (K : G ⧸ N → Inv A N) (g : G) : A := K (g : G ⧸ N)

lemma d_mk (K : G ⧸ N → Inv A N) (g h : G) :
    ((d K (g : G ⧸ N) (h : G ⧸ N) : Inv A N) : A) = d (pull K) g h := rfl

/-! The four maps. -/

variable (A N) in
/-- Inflation in degree one. -/
def inf1 : H1 (G ⧸ N) (Inv A N) →+ H1 G A :=
  QuotientAddGroup.map _ _
    { toFun := fun D => ⟨fun g => (D.1 g : A), fun g h => congrArg Subtype.val (D.2 g h)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      rintro D ⟨a, ha⟩
      exact ⟨a.1, fun g => congrArg Subtype.val (ha g)⟩)

variable (A N) in
/-- Restriction; the class is fixed by Step 2. -/
def res : H1 G A →+ Fixed A N :=
  AddMonoidHom.codRestrict (QuotientAddGroup.map _ _
    { toFun := fun F => rest ⟨F.1, cocycle_ad F⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      rintro F ⟨a, ha⟩
      exact ⟨a, fun n => ha n⟩)) (Fixed A N) (by
    intro x
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact fixed ⟨F.1, cocycle_ad F⟩)

variable (A N) in
/-- Inflation in degree two. -/
def inf2 : H2 (G ⧸ N) (Inv A N) →+ H2 G A :=
  QuotientAddGroup.map _ _
    { toFun := fun c => ⟨fun g h => (c.1 g h : A), fun x y z =>
        congrArg Subtype.val (c.2 (x : G ⧸ N) y z)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      rintro c ⟨F, hF⟩
      exact ⟨fun g => F g, funext fun g => funext fun h =>
        congrArg Subtype.val (congrFun (congrFun hF g) h)⟩)

variable (A N) in
def adRes : Ad A N →+ Fixed A N where
  toFun F := ⟨QuotientAddGroup.mk (rest F), fixed F⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (A N) in
def adDesc : Ad A N →+ H2 (G ⧸ N) (Inv A N) where
  toFun F := QuotientAddGroup.mk (desc F)
  map_zero' := by
    rw [← QuotientAddGroup.mk_zero]
    refine congrArg _ (Subtype.ext (funext fun x => funext fun y => Subtype.ext ?_))
    change d (0 : G → A) _ _ = 0
    simp [d]
  map_add' F J := by
    rw [← QuotientAddGroup.mk_add]
    refine congrArg _ (Subtype.ext (funext fun x => funext fun y => Subtype.ext ?_))
    exact congrFun (congrFun (d_add F.1 J.1) _) _

lemma adRes_surj : Function.Surjective (adRes A N) := by
  rintro ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨F, rfl⟩ := extend f hx
  exact ⟨F, rfl⟩

/-- The coboundary `da` of an element of `A`. -/
def cob (a : A) : Z1 G A := ⟨fun g => g • a - a, fun g h => by
  simp only [smul_sub, mul_smul]; abel⟩

/-- Step 3. The class of `dF` depends only on the class of the restriction. -/
lemma same (F : Ad A N) (h : adRes A N F = 0) : adDesc A N F = 0 := by
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp (congrArg Subtype.val h)
  let E : Ad A N := F - ⟨(cob a).1, cocycle_ad _⟩
  obtain ⟨K, hK⟩ := drop E (fun n hn => sub_eq_zero.mpr (ha ⟨n, hn⟩))
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨K, funext fun x => funext fun y => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  apply Subtype.ext
  rw [desc_mk, d_mk, show pull K = E.1 from funext hK]
  have : F.1 = E.1 + (cob a).1 := (sub_add_cancel F.1 (cob a).1).symm
  rw [this, d_add, Z1.d, add_zero]

variable (A N) in
/-- Step 3. The transgression. -/
def tg : Fixed A N →+ H2 (G ⧸ N) (Inv A N) :=
  (adRes A N).liftOfSurjective adRes_surj ⟨adDesc A N, fun F h => same F h⟩

lemma tg_ad (F : Ad A N) : tg A N (adRes A N F) = adDesc A N F :=
  (adRes A N).liftOfRightInverse_comp_apply _ _ _ F

/-- Step 4 at `H¹(Q, A^N)`. -/
lemma inf1_inj : Function.Injective (inf1 A N) := by
  apply (injective_iff_map_eq_zero _).2
  intro x h
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  have ha' (g : G) : (D.1 g : A) = g • a - a := ha g
  have inv : a ∈ Inv A N := by
    intro n hn
    have := ha' n
    rw [(QuotientGroup.eq_one_iff n).mpr hn, Z1.one D] at this
    exact sub_eq_zero.mp this.symm
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨⟨a, inv⟩, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact Subtype.ext (ha' g)

/-- Step 4 at `H¹(G, A)`. -/
lemma exact1 : (inf1 A N).range = (res A N).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr ⟨0, fun n => ?_⟩)
    change (D.1 ((n : G) : G ⧸ N) : A) = _
    rw [(QuotientGroup.eq_one_iff _).mpr n.2, Z1.one D, smul_zero, sub_zero]
    rfl
  · obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective x
    intro h
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp (congrArg Subtype.val h)
    obtain ⟨K, hK⟩ := drop ⟨(F - cob a).1, cocycle_ad _⟩ (fun n hn => sub_eq_zero.mpr (ha ⟨n, hn⟩))
    have hZ : K ∈ Z1 (G ⧸ N) (Inv A N) := by
      intro x y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      apply Subtype.ext
      change (K ((g * h : G) : G ⧸ N) : A) = K g + g • (K h : A)
      rw [hK, hK, hK]
      exact (F - cob a).2 g h
    refine ⟨QuotientAddGroup.mk ⟨K, hZ⟩, QuotientAddGroup.eq.mpr ⟨a, fun g => ?_⟩⟩
    change -(K g : A) + F.1 g = _
    rw [hK]
    change -(F.1 g - (g • a - a)) + F.1 g = _
    abel

/-- Step 5. -/
lemma exact2 : (res A N).range = (tg A N).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (tg_ad ⟨F.1, cocycle_ad F⟩).trans ((QuotientAddGroup.eq_zero_iff _).mpr ⟨0, ?_⟩)
    funext x y
    apply Subtype.ext
    change d F.1 _ _ = ((d (0 : G ⧸ N → Inv A N) x y : Inv A N) : A)
    rw [Z1.d F]
    simp [d]
  · obtain ⟨F, rfl⟩ := adRes_surj x
    intro h
    rw [AddMonoidHom.mem_ker, tg_ad] at h
    obtain ⟨K, hK⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    have hd (g h : G) : d F.1 g h = d (pull K) g h := by
      rw [← desc_mk, hK, d_mk]
    have F1 : F.1 1 = 0 := by simpa using (F.2 1 N.one_mem 1).1
    have K1 : (K 1 : A) = 0 := by
      change pull K 1 = 0
      have := hd 1 1
      simpa [d, F1] using this.symm
    let J : G → A := F.1 - pull K
    have hJ : J ∈ Z1 G A := ofd (by
      funext g h
      change d (F.1 - pull K) g h = 0
      rw [sub_eq_add_neg, d_add, d_neg]
      change d F.1 g h + -d (pull K) g h = 0
      rw [hd, add_neg_cancel])
    refine ⟨QuotientAddGroup.mk ⟨J, hJ⟩, Subtype.ext (congrArg (QuotientAddGroup.mk (s := B1 N A))
      (Subtype.ext (funext fun n => ?_)))⟩
    change F.1 n - (K ((n : G) : G ⧸ N) : A) = F.1 n
    rw [(QuotientGroup.eq_one_iff _).mpr n.2, K1, sub_zero]

/-- Step 6. -/
lemma exact3 : (tg A N).range = (inf2 A N).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨F, rfl⟩ := adRes_surj y
    rw [tg_ad]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨F.1, funext fun g => funext fun h => desc_mk F g h⟩
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
    intro h
    obtain ⟨F, hF⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    have hc (g h : G) : (c.1 g h : A) = d F g h := congrFun (congrFun hF g) h
    have left (y : G ⧸ N) : c.1 1 y = c.1 1 1 := by
      have := c.2 1 1 y
      simp only [one_smul, one_mul, sub_self, zero_add] at this
      exact sub_eq_zero.mp this
    have right (y : G ⧸ N) : c.1 y 1 = y • c.1 1 1 := by
      have := c.2 y 1 1
      simp only [mul_one, sub_add_cancel] at this
      exact (sub_eq_zero.mp this).symm
    -- subtract the coboundary of the constant `c(1,1)`
    let k : G ⧸ N → Inv A N := fun _ => c.1 1 1
    let F' : G → A := F - fun _ => (c.1 1 1 : A)
    have hd (g h : G) : d F' g h = ((c.1 g h - d k (g : G ⧸ N) (h : G ⧸ N) : Inv A N) : A) := by
      change d (F - pull k) g h = (c.1 g h : A) - ((d k (g : G ⧸ N) (h : G ⧸ N) : Inv A N) : A)
      rw [sub_eq_add_neg, d_add, d_neg, hc, d_mk, sub_eq_add_neg]
      rfl
    have hF' : F' ∈ Ad A N := by
      rw [ad_iff]
      intro n hn g
      rw [hd, hd, (QuotientGroup.eq_one_iff n).mpr hn, left, right (g : G ⧸ N)]
      constructor <;> simp [d, k]
    refine ⟨adRes A N ⟨F', hF'⟩, ?_⟩
    rw [tg_ad]
    refine QuotientAddGroup.eq.mpr ⟨k, funext fun x => funext fun y => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    have : (desc ⟨F', hF'⟩).1 g h = c.1 g h - d k (g : G ⧸ N) (h : G ⧸ N) :=
      Subtype.ext ((desc_mk _ g h).trans (hd g h))
    change -(desc ⟨F', hF'⟩).1 g h + c.1 g h = _
    rw [this]
    abel

variable (A N) in
/-- grp.cohomology.five-term.proof. Exactness, and the description of the transgression: a cocycle
with a fixed class has an adapted extension `F`, and for each one `dF` is a cocycle on the quotient
that represents the transgression. -/
theorem fiveTerm :
    (Function.Injective (inf1 A N) ∧ (inf1 A N).range = (res A N).ker ∧
      (res A N).range = (tg A N).ker ∧ (tg A N).range = (inf2 A N).ker) ∧
    ∀ (f : Z1 N A) (hf : (QuotientAddGroup.mk f : H1 N A) ∈ Fixed A N),
      (∃ F : Ad A N, ∀ n : N, F.1 n = f.1 n) ∧
      ∀ F : Ad A N, (∀ n : N, F.1 n = f.1 n) →
        ∃ c : Z2 (G ⧸ N) (Inv A N), (∀ g h : G, (c.1 g h : A) = d F.1 g h) ∧
          tg A N ⟨QuotientAddGroup.mk f, hf⟩ = QuotientAddGroup.mk c := by
  refine ⟨⟨inf1_inj, exact1, exact2, exact3⟩, fun f hf => ⟨?_, fun F hF => ?_⟩⟩
  · obtain ⟨F, rfl⟩ := extend f hf
    exact ⟨F, fun _ => rfl⟩
  · obtain rfl : rest F = f := Subtype.ext (funext hF)
    exact ⟨desc F, desc_mk F, tg_ad F⟩

end
end Arche.Lessons.LowDegree.FiveTerm
