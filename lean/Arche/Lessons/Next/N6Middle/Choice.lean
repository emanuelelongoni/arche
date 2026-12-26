import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic

/-!
# All choices at once

Certificate for `x.cat.middle.no-choice.solution`. The connecting homomorphism of the snake lemma is
computed for multiplication by `d` on the row `0 → ℤ → ℤ → ℤ/n → 0`, then the pullback in its proof
is described, and a pullback of an epic homomorphism of monoids is shown not to be epic.
-/

namespace Arche.Lessons.Next.N6Middle.Choice

open Function

/-- Multiplication by `m` on the integers. -/
def mul (m : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (m : ℤ)

/-- The class of an integer modulo `m`. -/
def cls (m : ℕ) : ℤ →+ ZMod m := Int.castAddHom (ZMod m)

/-- The third vertical homomorphism: multiplication by `d` on `ℤ/n`. -/
def gam (n d : ℕ) : ZMod n →+ ZMod n := AddMonoidHom.mulLeft (d : ZMod n)

@[simp] lemma mul_apply (m : ℕ) (x : ℤ) : mul m x = m * x := rfl
@[simp] lemma cls_apply (m : ℕ) (x : ℤ) : cls m x = (x : ZMod m) := rfl
@[simp] lemma gam_apply (n d : ℕ) (x : ZMod n) : gam n d x = d * x := rfl

/-- The property that defines the connecting homomorphism in part (a) of `cat.abelian.snake`, for
the present diagram: `x : T → B`, `c : T → ker γ` and `a' : T → A'` with `g x = k c` and
`β x = f' a'` satisfy `δ c = q a'`. Here `ℤ/d` with `cls d` is the cokernel of `α = mul d`. -/
def IsConnecting (n d : ℕ) (δ : (gam n d).ker →+ ZMod d) : Prop :=
  ∀ (T : Type) [AddCommGroup T] (x : T →+ ℤ) (c : T →+ (gam n d).ker) (a' : T →+ ℤ),
    (cls n).comp x = (gam n d).ker.subtype.comp c → (mul d).comp x = (mul n).comp a' →
      δ.comp c = (cls d).comp a'

/-- The pullback of two homomorphisms of monoids: the pairs with the same image. -/
def Pull {A B C : Type*} [AddMonoid A] [AddMonoid B] [AddMonoid C] (f : A →+ C) (g : B →+ C) :
    AddSubmonoid (A × B) where
  carrier := {p | f p.1 = g p.2}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp [hp, hq]

/-- The pairs with the same image have the universal property of the pullback. -/
lemma pull_universal {A B C T : Type*} [AddMonoid A] [AddMonoid B] [AddMonoid C] [AddMonoid T]
    (f : A →+ C) (g : B →+ C) (x : T →+ A) (y : T →+ B) (h : f.comp x = g.comp y) :
    ∃! t : T →+ Pull f g, (∀ s, (t s).1.1 = x s) ∧ ∀ s, (t s).1.2 = y s := by
  refine ⟨(x.prod y).codRestrict (Pull f g) fun s => DFunLike.congr_fun h s,
    ⟨fun _ => rfl, fun _ => rfl⟩, fun t ht => ?_⟩
  ext s
  · exact ht.1 s
  · exact ht.2 s

/-! ### The diagram -/

lemma cls_eq_zero (m : ℕ) (x : ℤ) : cls m x = 0 ↔ (m : ℤ) ∣ x := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x m

lemma row_exact (m : ℕ) : Exact (mul m) (cls m) := by
  intro x
  rw [cls_eq_zero]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

lemma mul_injective {m : ℕ} (hm : 1 ≤ m) : Injective (mul m) := fun x y h =>
  mul_left_cancel₀ (by exact_mod_cast (by omega : m ≠ 0) : (m : ℤ) ≠ 0) h

lemma cls_surjective (m : ℕ) : Surjective (cls m) := ZMod.intCast_surjective

/-! ### Step 1 -/

/-- The class of `x` lies in the kernel exactly if `n` divides `d x`. -/
lemma mem_ker_iff (n d : ℕ) (x : ℤ) : (x : ZMod n) ∈ (gam n d).ker ↔ (n : ℤ) ∣ d * x := by
  rw [AddMonoidHom.mem_ker, ← cls_eq_zero]
  simp

/-- `n` divides `d x` exactly if `n / g` divides `x`. -/
lemma dvd_iff {n d : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    (n : ℤ) ∣ d * x ↔ ((n / n.gcd d : ℕ) : ℤ) ∣ x := by
  obtain ⟨g, n', d', hg, hco, hn', hd'⟩ := Nat.exists_coprime' (m := n) (n := d)
    (Nat.gcd_pos_of_pos_left _ hn)
  have hgcd : n.gcd d = g := by rw [hn', hd', Nat.gcd_mul_right, hco.gcd_eq_one, one_mul]
  have hq : n / n.gcd d = n' := by rw [hgcd, hn', Nat.mul_div_cancel _ hg]
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hq, hn', hd']
  push_cast
  rw [show (d' : ℤ) * g * x = (d' * x) * g by ring, mul_dvd_mul_iff_right hg0]
  exact ⟨fun h => (Nat.isCoprime_iff_coprime.mpr hco).dvd_of_dvd_mul_left h,
    fun h => h.mul_left _⟩

lemma mem_ker_iff' {n d : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    (x : ZMod n) ∈ (gam n d).ker ↔ ((n / n.gcd d : ℕ) : ℤ) ∣ x :=
  (mem_ker_iff n d x).trans (dvd_iff hn x)

/-- An integer behind a class. -/
def rep {n d : ℕ} (c : (gam n d).ker) : ℤ := (c : ZMod n).cast

lemma rep_spec {n d : ℕ} (c : (gam n d).ker) : ((rep c : ℤ) : ZMod n) = c :=
  ZMod.intCast_zmod_cast _

lemma mul_rep {n d : ℕ} (c : (gam n d).ker) : (d : ℤ) * rep c = n * (d * rep c / n) :=
  (Int.mul_ediv_cancel' ((mem_ker_iff n d _).mp (by rw [rep_spec]; exact c.2))).symm

/-- `d x / n` modulo `d` depends only on the class of `x`. -/
lemma rule {n d : ℕ} (hn : 1 ≤ n) {x y a b : ℤ} (hxy : (x : ZMod n) = y)
    (hx : d * x = n * a) (hy : d * y = n * b) : (a : ZMod d) = b := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp hxy
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨k, mul_left_cancel₀ hn0 ?_⟩
  linear_combination hx - hy + d * hk

/-- The homomorphism that sends the class of `x` to the class of `d x / n`. -/
def delta {n : ℕ} (d : ℕ) (hn : 1 ≤ n) : (gam n d).ker →+ ZMod d :=
  AddMonoidHom.mk' (fun c => ((d * rep c / n : ℤ) : ZMod d)) fun c c' => by
    rw [← Int.cast_add]
    refine rule hn (x := rep (c + c')) (y := rep c + rep c') ?_ (mul_rep _) ?_
    · rw [rep_spec, Int.cast_add, rep_spec, rep_spec]; rfl
    · linear_combination mul_rep c + mul_rep c'

lemma delta_eq {n d : ℕ} (hn : 1 ≤ n) (c : (gam n d).ker) {x a : ℤ} (hx : (x : ZMod n) = c)
    (ha : d * x = n * a) : delta d hn c = a :=
  rule hn ((rep_spec c).trans hx.symm) (mul_rep c) ha

lemma delta_connecting {n d : ℕ} (hn : 1 ≤ n) : IsConnecting n d (delta d hn) := by
  intro T _ x c a' hx ha
  ext t
  exact delta_eq hn (c t) (DFunLike.congr_fun hx t) (DFunLike.congr_fun ha t)

/-- The property determines the value at the class of `x`. -/
lemma connecting_apply {n d : ℕ} {δ : (gam n d).ker →+ ZMod d}
    (hδ : IsConnecting n d δ) (c : (gam n d).ker) {x a : ℤ} (hx : (x : ZMod n) = c)
    (ha : d * x = n * a) : δ c = a := by
  have := hδ ℤ (zmultiplesHom ℤ x) (zmultiplesHom _ c) (zmultiplesHom ℤ a)
    (by ext; simpa using hx) (by ext; simpa using ha)
  simpa using DFunLike.congr_fun this 1

lemma delta_injective {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) : Injective (delta d hn) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  -- `d x / n = d y` gives `x = n y`
  obtain ⟨y, hy⟩ := (cls_eq_zero d _).mp hc
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hx : rep c = n * y := by
    refine mul_left_cancel₀ hd0 ?_
    rw [mul_rep c, hy]; ring
  apply Subtype.ext
  rw [← rep_spec c, hx]
  simp

/-- The case `n = 4` and `d = 6`. -/
lemma ker_four_six : ((gam 4 6).ker : Set (ZMod 4)) = {0, 2} := by
  ext x
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, gam_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x
  decide

/-! ### Step 2 -/

/-- The kernel has `g` elements. -/
lemma card_ker {n d : ℕ} (hn : 1 ≤ n) : Nat.card (gam n d).ker = n.gcd d := by
  have hg : n.gcd d ∣ n := Nat.gcd_dvd_left _ _
  have hz : (gam n d).ker = AddSubgroup.zmultiples ((n / n.gcd d : ℕ) : ZMod n) := by
    ext c
    obtain ⟨x, rfl⟩ := cls_surjective n c
    rw [cls_apply, mem_ker_iff' hn, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm]⟩
    · rintro ⟨k, hk⟩
      have h1 : ((k * (n / n.gcd d : ℕ) : ℤ) : ZMod n) = x := by
        rw [← hk, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
      have h3 : ((n / n.gcd d : ℕ) : ℤ) ∣ n := by exact_mod_cast Nat.div_dvd_of_dvd hg
      exact (dvd_sub_left (Dvd.intro_left k rfl)).mp (h3.trans h2)
  rw [hz, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hg), Nat.div_div_self hg (by omega)]

/-- The pullback `P` is the group of the multiples of `n / g`. -/
def pullEquiv {n : ℕ} (d : ℕ) (hn : 1 ≤ n) :
    Pull (cls n) (gam n d).ker.subtype ≃+ AddSubgroup.zmultiples ((n / n.gcd d : ℕ) : ℤ) where
  toFun p := ⟨p.1.1, Int.mem_zmultiples_iff.mpr ((mem_ker_iff' hn _).mp (by
    have h : (p.1.1 : ZMod n) = p.1.2 := p.2
    rw [h]; exact p.1.2.2))⟩
  invFun x := ⟨(x, ⟨((x : ℤ) : ZMod n), (mem_ker_iff' hn _).mpr (Int.mem_zmultiples_iff.mp x.2)⟩),
    rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext p.2))
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Only `0` has finite order in `ℤ`, so there is only one homomorphism from the kernel. -/
lemma hom_eq_zero {n d : ℕ} (hn : 1 ≤ n) (s : (gam n d).ker →+ ℤ) : s = 0 := by
  ext c
  have h1 : n.gcd d • c = 0 := by rw [← card_ker hn]; exact card_nsmul_eq_zero'
  have h2 : n.gcd d • s c = 0 := by rw [← map_nsmul, h1, map_zero]
  exact (smul_eq_zero.mp h2).resolve_left (Nat.gcd_pos_of_pos_left _ hn).ne'

lemma section_iff {n d : ℕ} (hn : 1 ≤ n) :
    (∃ s : (gam n d).ker →+ ℤ, ∀ c, ((s c : ℤ) : ZMod n) = c) ↔ n.gcd d = 1 := by
  rw [← card_ker hn]
  constructor
  · rintro ⟨s, hs⟩
    have h0 : ∀ c : (gam n d).ker, c = 0 := fun c => Subtype.ext (by
      rw [← hs c, hom_eq_zero hn s]; simp)
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (h0 a).trans (h0 b).symm⟩, ⟨0⟩⟩
  · intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨0, fun c => by rw [Subsingleton.elim c 0]; simp⟩

/-! ### Step 3 -/

/-- The monoid of all integers `≤ 0`. -/
def Neg : AddSubmonoid ℤ where
  carrier := {x | x ≤ 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact add_nonpos ha hb

lemma mem_neg (x : ℤ) : x ∈ Neg ↔ x ≤ 0 := by
  rw [← AddSubmonoid.mem_carrier]; simp [Neg]

/-- The inclusion of the natural numbers. -/
def incl : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ

/-- The inclusion `ℕ → ℤ` is epic among monoids: `u (-k)` is an inverse of `u k = v k`. -/
lemma incl_epic {Q : Type*} [AddMonoid Q] (u v : ℤ →+ Q) (h : u.comp incl = v.comp incl) :
    u = v := by
  have hnat (k : ℕ) : u k = v k := DFunLike.congr_fun h k
  have hneg (k : ℕ) : u (-k) = v (-k) := by
    calc u (-k) = u (-k) + (v k + v (-k)) := by rw [← map_add]; simp
      _ = (u (-k) + u k) + v (-k) := by rw [hnat, add_assoc]
      _ = v (-k) := by rw [← map_add]; simp
  ext
  exact_mod_cast hnat 1

/-- The pullback has only the pair of `0` and `0`. -/
lemma pull_trivial (p : Pull incl Neg.subtype) : p = 0 := by
  obtain ⟨⟨a, b, hb⟩, h⟩ := p
  have h' : (a : ℤ) = b := h
  have hb' : b ≤ 0 := (mem_neg b).mp hb
  have ha : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha hb0
  rfl

/-- The projection from the pullback to the monoid of all integers `≤ 0`. -/
def proj : Pull incl Neg.subtype →+ Neg := (AddMonoidHom.snd ℕ Neg).comp (Pull _ _).subtype

lemma proj_not_epic : (AddMonoidHom.id Neg).comp proj = (0 : Neg →+ Neg).comp proj ∧
    AddMonoidHom.id Neg ≠ 0 := by
  constructor
  · ext p
    rw [pull_trivial p]; simp
  · intro h
    have := congrArg Subtype.val (DFunLike.congr_fun h ⟨-1, (mem_neg _).mpr (by norm_num)⟩)
    simp at this

/-- **Certificate for `x.cat.middle.no-choice.solution`.** First the diagram: exact rows, commuting
squares, and `ℤ/d` as the cokernel of `α`. Then (a), (b) and (c). -/
theorem noChoice :
    (∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
      -- the diagram
      (Injective (mul n) ∧ Exact (mul n) (cls n) ∧ Surjective (cls n) ∧
        (mul d).comp (mul n) = (mul n).comp (mul d) ∧
        (gam n d).comp (cls n) = (cls n).comp (mul d) ∧
        Exact (mul d) (cls d) ∧ Surjective (cls d)) ∧
      -- (a) the kernel, and the connecting homomorphism
      (∀ x : ℤ, (x : ZMod n) ∈ (gam n d).ker ↔ ((n / n.gcd d : ℕ) : ℤ) ∣ x) ∧
      (∃! δ : (gam n d).ker →+ ZMod d, IsConnecting n d δ) ∧
      (∀ δ : (gam n d).ker →+ ZMod d, IsConnecting n d δ →
        (∀ (x : ℤ) (hx : (x : ZMod n) ∈ (gam n d).ker),
          (n : ℤ) ∣ d * x ∧ δ ⟨x, hx⟩ = ((d * x / n : ℤ) : ZMod d)) ∧ Injective δ) ∧
      -- (b) the pullback, and the homomorphisms that choose
      (∃ e : Pull (cls n) (gam n d).ker.subtype ≃+
          AddSubgroup.zmultiples ((n / n.gcd d : ℕ) : ℤ),
        ∀ p, (e p : ℤ) = p.1.1 ∧ (p.1.2 : ZMod n) = ((e p : ℤ) : ZMod n)) ∧
      Nat.card (gam n d).ker = n.gcd d ∧
      (∀ s : (gam n d).ker →+ ℤ, s = 0) ∧
      ((∃ s : (gam n d).ker →+ ℤ, ∀ c, ((s c : ℤ) : ZMod n) = c) ↔ n.gcd d = 1)) ∧
    -- (a) for `n = 4` and `d = 6`
    (((gam 4 6).ker : Set (ZMod 4)) = {0, 2} ∧
      ∀ δ : (gam 4 6).ker →+ ZMod 6, IsConnecting 4 6 δ →
        δ 0 = 0 ∧ ∀ h : (2 : ZMod 4) ∈ (gam 4 6).ker, δ ⟨2, h⟩ = 3) ∧
    -- (c) `ℕ → ℤ` is epic among all monoids
    (∀ (Q : Type) [AddMonoid Q] (u v : ℤ →+ Q), u.comp incl = v.comp incl → u = v) ∧
    -- its pullback is `{0}`, and is not epic, not even among the commutative monoids
    (∀ p : Pull incl Neg.subtype, p = 0) ∧
    ¬ ∀ (Q : Type) [AddCommMonoid Q] (u v : Neg →+ Q), u.comp proj = v.comp proj → u = v := by
  refine ⟨fun n d hn hd => ⟨⟨mul_injective hn, row_exact n, cls_surjective n, ?_, ?_,
    row_exact d, cls_surjective d⟩, mem_ker_iff' hn, ?_, ?_, ⟨pullEquiv d hn, fun p =>
      ⟨rfl, p.2.symm⟩⟩, card_ker hn, hom_eq_zero hn, section_iff hn⟩,
    ⟨ker_four_six, fun δ hδ => ⟨map_zero δ, fun h => ?_⟩⟩,
    fun Q _ u v h => incl_epic u v h, pull_trivial, fun h => ?_⟩
  · ext; simp [mul_comm]
  · ext; simp
  · refine ⟨delta d hn, delta_connecting hn, fun δ hδ => ?_⟩
    ext c
    exact (connecting_apply hδ c (rep_spec c) (mul_rep c)).trans
      (delta_eq hn c (rep_spec c) (mul_rep c)).symm
  · intro δ hδ
    have heq : δ = delta d hn := by
      ext c
      exact (connecting_apply hδ c (rep_spec c) (mul_rep c)).trans
        (delta_eq hn c (rep_spec c) (mul_rep c)).symm
    refine ⟨fun x hx => ?_, heq ▸ delta_injective hn hd⟩
    have hdvd := (mem_ker_iff n d x).mp hx
    exact ⟨hdvd, connecting_apply hδ ⟨x, hx⟩ rfl (Int.mul_ediv_cancel' hdvd).symm⟩
  · have := connecting_apply hδ ⟨2, h⟩ (x := 2) (a := 3) rfl (by norm_num)
    simpa using this
  · exact proj_not_epic.2 (h Neg _ _ proj_not_epic.1)

end Arche.Lessons.Next.N6Middle.Choice
