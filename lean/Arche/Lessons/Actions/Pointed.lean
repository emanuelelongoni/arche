import Arche.Lessons.Actions.OrbitStabiliser

/-! A choice of partner for one lamp. All actions are on the left. -/
namespace Arche.Pointed

open MulAction Arche.Lessons.Actions.OrbitStabiliser

variable (G : Type*) [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- Pair the cosets with their destinations, then transport the mark and every command. -/
theorem pointedOrbit (x : X) :
    ∃ e : (G ⧸ stabilizer G x) ≃ ↥(orbit G x),
      (∀ g : G, (e (QuotientGroup.mk g)).val = g • x) ∧
      (e (QuotientGroup.mk 1)).val = x ∧
      (∀ (k : G) c, e (k • c) = k • e c) := by
  obtain ⟨p, rule, bij⟩ := orbitPairing G x
  refine ⟨Equiv.ofBijective p bij, rule, (rule 1).trans (one_smul G x), ?_⟩
  intro k c
  refine Quotient.inductionOn c ?_
  intro g
  apply Subtype.ext
  change (p (QuotientGroup.mk (k * g))).val = k • (p (QuotientGroup.mk g)).val
  rw [rule, rule, mul_smul]

/-- Run one command, undo it both ways, and compose with a second. -/
theorem commands (g k : G) (u : X) :
    g⁻¹ • (g • u) = u ∧ g • (g⁻¹ • u) = u ∧
    toPermHom G X g u = g • u ∧
    toPermHom G X (k * g) u = toPermHom G X k (toPermHom G X g u) :=
  ⟨inv_smul_smul g u, smul_inv_smul g u, rfl, mul_smul k g u⟩

abbrev Maps (X Y : Type*) [MulAction G X] [MulAction G Y] :=
  {f : X → Y // ∀ (k : G) u, f (k • u) = k • f u}

/-- Every command fixing the mark must fix its partner. -/
theorem evalFixes (x : X) (f : Maps G X Y) : stabilizer G x ≤ stabilizer G (f.val x) := by
  intro h hh
  rw [mem_stabilizer_iff] at hh ⊢
  rw [← f.property, hh]

/-- Every input has a name. The promised inclusion makes the output name independent. -/
theorem prescribe (x : X) (y : Y) (allX : ∀ u, ∃ g : G, g • x = u)
    (keep : stabilizer G x ≤ stabilizer G y) : ∃ f : Maps G X Y, f.val x = y := by
  have consistent (g t : G) (eq : g • x = t • x) : g • y = t • y :=
    (undo y g t).mpr (keep ((undo x g t).mp eq))
  choose name arrives using allX
  let f (u : X) := name u • y
  have rule (g : G) : f (g • x) = g • y := consistent _ g (arrives _)
  have mark : f x = y := by simpa using rule 1
  refine ⟨⟨f, ?_⟩, mark⟩
  intro k u
  rw [← arrives u, ← mul_smul, rule, mul_smul, rule]

/-- Evaluation bijects all equivariant maps with all eligible partners. -/
theorem classify (x : X) (allX : ∀ u, ∃ g : G, g • x = u) :
    Function.Bijective
      (fun f : Maps G X Y => (⟨f.val x, evalFixes G x f⟩ :
        {y : Y // stabilizer G x ≤ stabilizer G y})) := by
  constructor
  · intro f f' eq
    have same : f.val x = f'.val x := congrArg Subtype.val eq
    apply Subtype.ext
    funext u
    obtain ⟨g, rfl⟩ := allX u
    rw [f.property, f'.property, same]
  · intro y
    obtain ⟨f, hit⟩ := prescribe G x y.val allX y.property
    exact ⟨f, Subtype.ext hit⟩

/-- With both marks prescribed, surjectivity comes from the target.
    Test injectivity by reversing the inclusion and undoing a command. -/
theorem withMarks (x : X) (y : Y) (allX : ∀ u, ∃ g : G, g • x = u)
    (allY : ∀ v, ∃ g : G, g • y = v) :
    (∃ f : X → Y, (∀ (k : G) u, f (k • u) = k • f u) ∧ f x = y ∧ Function.Bijective f) ↔
      stabilizer G x = stabilizer G y := by
  constructor
  · rintro ⟨f, respects, rfl, inj, _⟩
    refine le_antisymm (evalFixes G x (⟨f, respects⟩ : Maps G X Y)) ?_
    intro h hh
    rw [mem_stabilizer_iff] at hh ⊢
    exact inj ((respects h x).trans hh)
  · intro same
    obtain ⟨f, mark⟩ := prescribe G x y allX same.le
    have rule (g : G) : f.val (g • x) = g • y := by rw [f.property, mark]
    have onto : Function.Surjective f.val := by
      intro v
      obtain ⟨g, rfl⟩ := allY v
      exact ⟨g • x, rule g⟩
    refine ⟨f.val, f.property, mark, ?_, onto⟩
    intro u v
    obtain ⟨g, rfl⟩ := allX u
    obtain ⟨t, rfl⟩ := allX v
    intro eq
    rw [rule, rule] at eq
    exact (undo x g t).mpr (same.ge ((undo y g t).mp eq))

theorem moveMark (a h : G) (y : Y) :
    h • (a • y) = a • y ↔ (a⁻¹ * h * a) • y = y := by
  rw [mul_smul, mul_smul]
  constructor
  · intro fixed
    rw [fixed, inv_smul_smul]
  · intro fixed
    rw [← smul_inv_smul a (h • (a • y)), fixed]

/-- H = a K a⁻¹ in elementwise form. No cardinality assumption. -/
theorem eraseMarks (x : X) (y : Y) (allX : ∀ u, ∃ g : G, g • x = u)
    (allY : ∀ v, ∃ g : G, g • y = v) :
    (∃ f : X → Y, (∀ (k : G) u, f (k • u) = k • f u) ∧ Function.Bijective f) ↔
      ∃ a : G, ∀ h : G, h • x = x ↔ (a⁻¹ * h * a) • y = y := by
  have atPartner (a : G) :
      (∃ f : X → Y, (∀ (k : G) u, f (k • u) = k • f u) ∧
        f x = a • y ∧ Function.Bijective f) ↔
      ∀ h : G, h • x = x ↔ (a⁻¹ * h * a) • y = y := by
    have reachable (v : Y) : ∃ g : G, g • (a • y) = v := by
      obtain ⟨g, rfl⟩ := allY v
      exact ⟨g * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩
    rw [withMarks G x _ allX reachable, SetLike.ext_iff]
    simp only [mem_stabilizer_iff, moveMark G a]
  constructor
  · rintro ⟨f, respects, bij⟩
    obtain ⟨a, ha⟩ := allY (f x)
    exact ⟨a, (atPartner a).mp ⟨f, respects, ha.symm, bij⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨f, respects, _, bij⟩ := (atPartner a).mpr ha
    exact ⟨f, respects, bij⟩

theorem realise {G : Type*} [Group G] (L : Subgroup G) :
    (∀ c : G ⧸ L, ∃ g : G, g • (QuotientGroup.mk 1 : G ⧸ L) = c) ∧
      stabilizer G (QuotientGroup.mk 1 : G ⧸ L) = L := by
  have carry (g : G) : g • (QuotientGroup.mk 1 : G ⧸ L) = QuotientGroup.mk g := by
    change QuotientGroup.mk (g * 1) = _
    rw [mul_one]
  constructor
  · exact fun c => Quotient.inductionOn c fun g => ⟨g, carry g⟩
  · ext g
    rw [mem_stabilizer_iff, carry, eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-! Lamps. False is red, true is blue, and the numbers 1, 2, 3 use indices 0, 1, 2. -/

abbrev S := Equiv.Perm (Fin 3)

structure Lamp where
  colour : Bool
  number : Fin 3

abbrev lamp := Lamp.mk

instance : MulAction S Lamp where
  smul g u := lamp u.colour (g u.number)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem reach (i j : Fin 3) : ∃ g : S, g i = j := by
  by_cases same : i = j
  · exact ⟨1, same⟩
  · exact ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩

theorem rowTest (c : Bool) (u : Lamp) :
    u ∈ orbit S (lamp c 0) ↔ u.colour = c := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro colour
    obtain ⟨g, hit⟩ := reach 0 u.number
    exact ⟨g, show lamp c (g 0) = u by rw [← colour, hit]⟩

abbrev Row (c : Bool) := ↥(orbit S (lamp c 0))
def light (c : Bool) (i : Fin 3) : Row c :=
  ⟨lamp c i, (rowTest c _).mpr rfl⟩

theorem readLight {c : Bool} (u : Row c) : light c u.val.number = u := by
  apply Subtype.ext
  change lamp c u.val.number = u.val
  exact congrArg (fun b => lamp b u.val.number) ((rowTest c _).mp u.property).symm

/-- Change just the colour. Each orbit is the full row. -/
theorem rows :
    Disjoint (orbit S (lamp false 0)) (orbit S (lamp true 0)) ∧
    stabilizer S (lamp false 0) = stabilizer S (lamp true 0) ∧
    (∃ e : Row false ≃ Row true, (∀ i, e (light false i) = light true i) ∧
      (∀ (g : S) u, e (g • u) = g • e u)) := by
  let e : Row false ≃ Row true :=
    ⟨fun u => light true u.val.number, fun u => light false u.val.number,
      fun u => readLight u, fun u => readLight u⟩
  refine ⟨?_, ?_, e, fun _ => rfl, fun _ _ => rfl⟩
  · rw [Set.disjoint_left]
    intro u red blue
    exact Bool.false_ne_true (((rowTest false u).mp red).symm.trans ((rowTest true u).mp blue))
  · ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    change lamp false (g 0) = lamp false 0 ↔ lamp true (g 0) = lamp true 0
    simp [lamp]

abbrev swap23 : S := Equiv.swap 1 2
abbrev swap12 : S := Equiv.swap 0 1

/-- Even a function with no injectivity or surjectivity requirement cannot respect the circles. -/
theorem obstruction :
    ¬ ∃ f : Row false → Row true,
      (∀ (g : S) u, f (g • u) = g • f u) ∧ f (light false 0) = light true 1 := by
  rintro ⟨f, respects, marked⟩
  have red : swap23 • light false 0 = light false 0 := rfl
  have blue : swap23 • light true 1 = light true 2 := rfl
  have clash := respects swap23 (light false 0)
  rw [red, marked, blue] at clash
  exact (by decide : (1 : Fin 3) ≠ 2) (congrArg (fun u : Row true => u.val.number) clash)

/-! Compare two numberings in the three-coset question. -/

abbrev H := stabilizer S (0 : Fin 3)
abbrev K := stabilizer S (1 : Fin 3)

theorem labels (i : Fin 3) : ∃ e : (S ⧸ stabilizer S i) ≃ Fin 3,
    (∀ g : S, e (QuotientGroup.mk g) = g i) ∧ (∀ (k : S) c, e (k • c) = k (e c)) := by
  obtain ⟨p, rule, _, respects⟩ := pointedOrbit S i
  have full : Function.Bijective (fun c => (p c).val) := by
    refine ⟨fun _ _ h => p.injective (Subtype.ext h), ?_⟩
    intro j
    obtain ⟨g, hit⟩ := reach i j
    exact ⟨QuotientGroup.mk g, (rule g).trans hit⟩
  refine ⟨Equiv.ofBijective _ full, rule, ?_⟩
  intro k c
  exact congrArg Subtype.val (respects k c)

theorem survives (i : Fin 3) (fixed : swap23 i = i) : i = 0 := by
  fin_cases i
  · rfl
  · exact False.elim ((by decide : (2 : Fin 3) ≠ 1) fixed)
  · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) fixed)

theorem threeCosets :
    (∃ e : (S ⧸ H) ≃ (S ⧸ K), (∀ (k : S) c, e (k • c) = k • e c) ∧
      (∀ g : S, e (QuotientGroup.mk g) = QuotientGroup.mk (g * swap12)) ∧
      (∀ f : Maps S (S ⧸ H) (S ⧸ K), f.val = e)) ∧
    (¬ ∃ f : Maps S (S ⧸ H) (S ⧸ K),
      f.val (QuotientGroup.mk 1) = QuotientGroup.mk 1) ∧
    H ≠ K ∧ (∀ h : S, h ∈ H ↔ swap12⁻¹ * h * swap12 ∈ K) := by
  obtain ⟨r, red, rmove⟩ := labels 0
  obtain ⟨b, blue, bmove⟩ := labels 1
  let base : S ⧸ H := QuotientGroup.mk 1
  have start : r base = 0 := red 1
  -- A command fixing the first label fixes its partner, leaving one choice.
  have forced (f : Maps S (S ⧸ H) (S ⧸ K)) : b (f.val base) = 0 := by
    have stays : swap23 • base = base := by
      apply r.injective
      rw [rmove, start]
      rfl
    apply survives
    rw [← bmove, ← f.property, stays]
  -- Pair equal labels. Verify equivariance and read the concrete rule from the labels.
  let e := r.trans b.symm
  have agree (c : S ⧸ H) : b (e c) = r c := b.apply_symm_apply _
  have respects (k : S) (c : S ⧸ H) : e (k • c) = k • e c := by
    apply b.injective
    rw [agree, rmove, bmove, agree]
  have rule (g : S) : e (QuotientGroup.mk g) = QuotientGroup.mk (g * swap12) := by
    apply b.injective
    rw [agree, red, blue]
    rfl
  refine ⟨⟨e, respects, rule, ?_⟩, ?_, ?_, ?_⟩
  · intro f
    have hit : f.val base = e base := b.injective ((forced f).trans ((agree base).trans start).symm)
    funext c
    obtain ⟨g, hg⟩ := (realise H).1 c
    change g • base = c at hg
    rw [← hg, f.property, hit, respects]
  · rintro ⟨f, mark⟩
    have impossible := forced f
    change f.val base = _ at mark
    rw [mark, blue] at impossible
    exact (by decide : (1 : Fin 3) ≠ 0) impossible
  · intro same
    have fixes : swap23 ∈ H := rfl
    rw [same] at fixes
    exact (by decide : (2 : Fin 3) ≠ 1) fixes
  · intro h
    exact moveMark S swap12 h (1 : Fin 3)

theorem onlyPartner (f : Maps S (Row false) (Row true)) : f.val (light false 0) = light true 0 := by
  have eq := f.property swap23 (light false 0)
  have fixed : swap23 • light false 0 = light false 0 := rfl
  rw [fixed] at eq
  have unique := survives _ (congrArg (fun u : Row true => u.val.number) eq.symm)
  exact (readLight _).symm.trans (congrArg (light true) unique)

end Arche.Pointed
