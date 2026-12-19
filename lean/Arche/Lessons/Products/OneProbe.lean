import Arche.Lessons.Products.DirectProduct

/-! Which common source suffices? M084, with the original pairing and kernel route. -/
namespace Arche.OneProbe

open Arche.Lessons.Products.DirectProduct

/-- Singleton requests recover unique entries, then a function on an arbitrary set. -/
theorem singletonTest {P X Y S : Type*} (p : P → X) (q : P → Y)
    (test : ∀ (a : Unit → X) (b : Unit → Y), ∃! u : Unit → P, p ∘ u = a ∧ q ∘ u = b)
    (a : S → X) (b : S → Y) : ∃! u : S → P, p ∘ u = a ∧ q ∘ u = b := by
  have entry (g : X) (h : Y) : ∃! t, p t = g ∧ q t = h := by
    obtain ⟨u, ⟨l, r⟩, only⟩ := test (fun _ => g) (fun _ => h)
    refine ⟨u (), ⟨congrFun l (), congrFun r ()⟩, ?_⟩
    rintro t ⟨ht, ht'⟩
    exact congrFun (only (fun _ => t) ⟨funext fun _ => ht, funext fun _ => ht'⟩) ()
  choose u hu using fun s => (entry (a s) (b s)).exists
  refine ⟨u, ⟨funext fun s => (hu s).1, funext fun s => (hu s).2⟩, ?_⟩
  rintro v ⟨l, r⟩
  exact funext fun s => (entry (a s) (b s)).unique ⟨congrFun l s, congrFun r s⟩ (hu s)

variable {P G H : Type*} [Group P] [Group G] [Group H]

/-- At one specified source, all requests and exactly one lift for each. -/
def Test (S : Type*) [Group S] (p : P →* G) (q : P →* H) : Prop :=
  ∀ (a : S →* G) (b : S →* H), ∃! u : S →* P, p.comp u = a ∧ q.comp u = b

abbrev PointGroup := PUnit.{1}
abbrev BitGroup := Multiplicative (ZMod 2)
abbrev Integers := Multiplicative ℤ
def gen : Integers := Multiplicative.ofAdd 1
def toBits : PointGroup →* BitGroup := 1

def parity : Integers →* BitGroup where
  toFun n := Multiplicative.ofAdd (n.toAdd : ZMod 2)
  map_one' := congrArg Multiplicative.ofAdd (Int.cast_zero (R := ZMod 2))
  map_mul' n m := congrArg Multiplicative.ofAdd (Int.cast_add n.toAdd m.toAdd)

theorem terminal (S : Type*) [Group S] : ∃! _ : S →* PointGroup, True :=
  ⟨1, trivial, fun _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

/-- All points of a group obtained from the trivial group are its identity. -/
theorem point (a : PointGroup →* G) : a = 1 := MonoidHom.ext fun x => by
  rw [Subsingleton.elim x (1 : PointGroup)]
  exact a.map_one

/-- Smith §12.1(b). Both requests and the only possible lift are forced. -/
theorem pointTest (p : P →* G) (q : P →* H) : Test PointGroup p q := by
  intro a b
  refine ⟨1, ⟨(point _).trans (point a).symm, (point _).trans (point b).symm⟩, ?_⟩
  exact fun f _ => point f

theorem missedRow :
    Test PointGroup toBits toBits ∧
    (¬ ∃ f : BitGroup →* PointGroup,
      toBits.comp f = MonoidHom.id BitGroup ∧ toBits.comp f = 1) ∧
    (¬ ∃ f : Integers →* PointGroup, toBits.comp f = parity ∧ toBits.comp f = 1) ∧
    ¬ HasProductProperty toBits toBits := by
  have passes := pointTest toBits toBits
  let bit := Multiplicative.ofAdd (1 : ZMod 2)
  have missing : ∀ t, (toBits t, toBits t) ≠ (bit, (1 : BitGroup)) := by
    intro t h
    exact (by decide : (1 : BitGroup) ≠ bit) (congrArg Prod.fst h)
  have fails : ¬ ∃ f : BitGroup →* PointGroup,
      toBits.comp f = MonoidHom.id BitGroup ∧ toBits.comp f = 1 := by
    rintro ⟨f, l, r⟩
    exact missing (f bit) (Prod.ext (DFunLike.congr_fun l bit) (DFunLike.congr_fun r bit))
  refine ⟨passes, fails, ?_, fun h => fails (h BitGroup _ _).exists⟩
  rintro ⟨f, l, r⟩
  have odd : parity gen = bit := congrArg Multiplicative.ofAdd Int.cast_one
  exact missing (f gen) (Prod.ext ((DFunLike.congr_fun l gen).trans odd) (DFunLike.congr_fun r gen))

universe u

/-- grp.products.terminal-probe.witness, exception. Test each identity at a nonidentity. -/
theorem trivialCandidate {P G H : Type u} [Group P] [Group G] [Group H]
    [Subsingleton P] (p : P →* G) (q : P →* H) :
    (Nontrivial G → ¬ ∃ f : G →* P, p.comp f = MonoidHom.id G ∧ q.comp f = 1) ∧
    (Nontrivial H → ¬ ∃ f : H →* P, p.comp f = 1 ∧ q.comp f = MonoidHom.id H) ∧
    (HasProductProperty p q ↔ Subsingleton G ∧ Subsingleton H) := by
  have obstruction {A : Type u} [Group A] [Nontrivial A] (r : P →* A) (f : A →* P)
      (eq : r.comp f = MonoidHom.id A) : False := by
    obtain ⟨x, hx⟩ := exists_ne (1 : A)
    have value : r (f x) = x := DFunLike.congr_fun eq x
    rw [Subsingleton.elim (f x) 1, map_one] at value
    exact hx value.symm
  have left : Nontrivial G → ¬ ∃ f : G →* P, p.comp f = MonoidHom.id G ∧ q.comp f = 1 := by
    rintro h ⟨f, eq, _⟩
    exact obstruction p f eq
  have right : Nontrivial H → ¬ ∃ f : H →* P, p.comp f = 1 ∧ q.comp f = MonoidHom.id H := by
    rintro h ⟨f, _, eq⟩
    exact obstruction q f eq
  refine ⟨left, right, ?_, ?_⟩
  · intro test
    exact ⟨(subsingleton_or_nontrivial G).resolve_right fun h => left h (test G _ _).exists,
      (subsingleton_or_nontrivial H).resolve_right fun h => right h (test H _ _).exists⟩
  · rintro ⟨hG, hH⟩ S _ a b
    exact ⟨1, ⟨MonoidHom.ext fun _ => Subsingleton.elim _ _,
      MonoidHom.ext fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

/-- The bijection is between sets. Its inverse uses zpow_add in exponentHom. -/
def evaluation (G : Type*) [Group G] : (Integers →* G) ≃ G where
  toFun f := f gen
  invFun := exponentHom
  left_inv f := by
    apply MonoidHom.ext
    intro n
    have written : gen ^ n.toAdd = n := by
      change n.toAdd * 1 = n.toAdd
      exact mul_one _
    exact (map_zpow f gen n.toAdd).symm.trans (congrArg f written)
  right_inv := zpow_one

variable (p : P →* G) (q : P →* H)

/-- Translate a request and its lifts along the three evaluation bijections. -/
theorem entries : Test Integers p q ↔ ∀ z : G × H, ∃! x : P, (p x, q x) = z := by
  constructor
  · intro test z
    obtain ⟨u, ⟨l,r⟩, only⟩ := test ((evaluation G).symm z.1) ((evaluation H).symm z.2)
    refine ⟨u gen, Prod.ext ((DFunLike.congr_fun l gen).trans ((evaluation G).apply_symm_apply _))
      ((DFunLike.congr_fun r gen).trans ((evaluation H).apply_symm_apply _)), ?_⟩
    intro x hx
    let v := (evaluation P).symm x
    have vx : v gen = x := (evaluation P).apply_symm_apply x
    have left : p.comp v = (evaluation G).symm z.1 :=
      (evaluation G).injective ((congrArg p vx).trans ((congrArg Prod.fst hx).trans
        ((evaluation G).apply_symm_apply _).symm))
    have right : q.comp v = (evaluation H).symm z.2 :=
      (evaluation H).injective ((congrArg q vx).trans ((congrArg Prod.snd hx).trans
        ((evaluation H).apply_symm_apply _).symm))
    exact vx.symm.trans (DFunLike.congr_fun (only v ⟨left, right⟩) gen)
  · intro rows a b
    obtain ⟨x, hx, only⟩ := rows (a gen, b gen)
    let u := (evaluation P).symm x
    have ux : u gen = x := (evaluation P).apply_symm_apply x
    refine ⟨u, ⟨(evaluation G).injective ((congrArg p ux).trans (congrArg Prod.fst hx)),
      (evaluation H).injective ((congrArg q ux).trans (congrArg Prod.snd hx))⟩, ?_⟩
    rintro v ⟨l,r⟩
    exact (evaluation P).injective ((only (v gen) (Prod.ext (DFunLike.congr_fun l gen)
      (DFunLike.congr_fun r gen))).trans ux.symm)

/-- Extract the inverse as a function. Multiplication must be checked before using it. -/
theorem inverseMap (test : Test Integers p q) :
    ∃ r : G × H →* P, (∀ x, r (p x, q x) = x) ∧ (∀ z, (p (r z), q (r z)) = z) := by
  let θ := p.prod q
  have rows : ∀ z, ∃! x, θ x = z := (entries p q).mp test
  choose r hr using fun z => (rows z).exists
  have back (x) : r (θ x) = x := (rows _).unique (hr _) rfl
  have mul (z w) : r (z * w) = r z * r w := by
    apply (rows _).unique (hr _)
    rw [map_mul, hr, hr]
  exact ⟨MonoidHom.mk' r mul, back, hr⟩

/-- At every source, pair the two requests and apply the inverse. -/
theorem allSources (test : Test Integers p q) (S : Type*) [Group S] : Test S p q := by
  obtain ⟨r, back, out⟩ := inverseMap p q test
  intro a b
  let pair := a.prod b
  refine ⟨r.comp pair, ⟨MonoidHom.ext fun s => congrArg Prod.fst (out (pair s)),
    MonoidHom.ext fun s => congrArg Prod.snd (out (pair s))⟩, ?_⟩
  rintro v ⟨l,r'⟩
  apply MonoidHom.ext
  intro s
  exact (back (v s)).symm.trans (congrArg r (Prod.ext (DFunLike.congr_fun l s)
    (DFunLike.congr_fun r' s) : (p (v s), q (v s)) = pair s))

theorem oneSourceIff : (∀ (S : Type) [Group S], Test S p q) ↔ Test Integers p q :=
  ⟨fun all => all Integers, fun t => allSources p q t⟩

/-- The second reading multiplies both entries. Its product law swaps the middle terms. -/
def mix (A : Type*) [CommGroup A] : A × A →* A where
  toFun x := x.1 * x.2
  map_one' := one_mul _
  map_mul' x y := mul_mul_mul_comm x.1 y.1 x.2 y.2

theorem mixedReadings (A : Type*) [CommGroup A] (S : Type*) [Group S] :
    Test S (MonoidHom.fst A A) (mix A) := by
  apply allSources
  apply (entries _ _).mpr
  rintro ⟨g, h⟩
  refine ⟨(g, g⁻¹ * h), Prod.ext rfl (mul_inv_cancel_left g h), ?_⟩
  rintro ⟨x, y⟩ eq
  have first : x = g := congrArg Prod.fst eq
  have second : x * y = h := congrArg Prod.snd eq
  subst x
  exact Prod.ext rfl ((inv_mul_cancel_left g y).symm.trans (congrArg (g⁻¹ * ·) second))

end Arche.OneProbe
