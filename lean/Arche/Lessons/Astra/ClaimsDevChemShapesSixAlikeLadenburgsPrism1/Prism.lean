import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesSixAlikeLadenburgsPrism1.Prism

abbrev Town := Fin 6
abbrev Motion := Town × Bool

def act (m : Motion) (i : Town) := if m.2 then m.1 - i else m.1 + i

abbrev adj (i j : Town) := j = i+1 ∨ j = i-1

theorem distinct : Function.Injective act := by
  have h : ∀ m n : Motion, act m 0 = act n 0 → act m 1 = act n 1 → m = n := by
    decide +kernel
  exact fun m n e => h m n (congrFun e 0) (congrFun e 1)

lemma ring_action (f : Town → Town) (inj : Function.Injective f)
    (pres : ∀ i j, adj i j → adj (f i) (f j)) : ∃ m, f = act m := by
  have starts : ∀ i j, adj i j → ∃ m, act m 0 = i ∧ act m 1 = j := by decide +kernel
  obtain ⟨m,h₀,h₁⟩ := starts _ _ (pres 0 1 (by decide))
  have next : ∀ (m : Motion) (i j k u : Town),
      adj i j → adj j k → i ≠ k → adj (act m j) u → u ≠ act m i → u = act m k := by
    decide +kernel
  have step (i j k : Town) (p : adj i j) (q : adj j k) (ne : i ≠ k)
      (a : act m i = f i) (b : act m j = f j) : act m k = f k :=
    (next m i j k _ p q ne (by rw [b]; exact pres j k q)
      (by rw [a]; exact inj.ne ne.symm)).symm
  have h₂ := step 0 1 2 (by decide) (by decide) (by decide) h₀ h₁
  have h₃ := step 1 2 3 (by decide) (by decide) (by decide) h₁ h₂
  have h₄ := step 2 3 4 (by decide) (by decide) (by decide) h₂ h₃
  have h₅ := step 3 4 5 (by decide) (by decide) (by decide) h₃ h₄
  refine ⟨m, ?_⟩
  symm
  funext i
  fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅

/-- Subtract one from each label of the reading. Modulo 3 identifies
the vertical columns and modulo 2 identifies the two levels. -/
noncomputable def distSq (a h : ℝ) (i j : Town) :=
  (if i.val % 3 = j.val % 3 then 0 else a^2) + (if i.val % 2 = j.val % 2 then 0 else h^2)

lemma longest (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (i j : Town) :
    distSq a h i j = a^2+h^2 ↔ adj i j := by
  have e : ∀ i j : Town, adj i j ↔ i.val % 3 ≠ j.val % 3 ∧ i.val % 2 ≠ j.val % 2 := by decide
  rw [e]
  unfold distSq
  split_ifs <;> simp_all <;> linarith [pow_pos ha 2, pow_pos hh 2]

theorem motions (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (f : Town → Town) :
    (∀ i j, distSq a h (f i) (f j) = distSq a h i j) ↔ ∃ m, f = act m := by
  constructor
  · intro p
    apply ring_action f
    · intro i j e
      have z : distSq a h i j = 0 := by rw [← p, e]; simp [distSq]
      have pair : ∀ i j : Town, i.val % 3 = j.val % 3 → i.val % 2 = j.val % 2 → i = j := by decide
      have pa := pow_pos ha 2
      have ph := pow_pos hh 2
      unfold distSq at z
      split_ifs at z <;> first | exact pair i j (by assumption) (by assumption) | linarith
    · intro i j e
      exact (longest a h ha hh _ _).mp ((p i j).trans ((longest a h ha hh _ _).mpr e))
  · rintro ⟨m,rfl⟩ i j
    have eqs : ∀ (m : Motion) (i j : Town),
        ((act m i).val % 3 = (act m j).val % 3 ↔ i.val % 3 = j.val % 3) ∧
        ((act m i).val % 2 = (act m j).val % 2 ↔ i.val % 2 = j.val % 2) := by decide +kernel
    simp only [distSq,(eqs m i j).1,(eqs m i j).2]

/-- Squared chord length in units of the squared hexagon side. -/
def chord (i j : Town) : ℕ := ![0,1,3,4,3,1] (j-i)
noncomputable def hexSq (a : ℝ) (i j : Town) : ℝ := (chord i j : ℝ) * a^2

theorem hex_motions (a : ℝ) (ha : 0 < a) (f : Town → Town) :
    (∀ i j, hexSq a (f i) (f j) = hexSq a i j) ↔ ∃ m, f = act m := by
  have e : ∀ i j : Town, (chord i j = 0 ↔ i = j) ∧ (chord i j = 1 ↔ adj i j) := by decide
  constructor
  · intro p
    have pres (i j : Town) : chord (f i) (f j) = chord i j := by
      exact_mod_cast mul_right_cancel₀ (pow_pos ha 2).ne' (p i j)
    apply ring_action f
    · intro i j h
      apply (e i j).1.mp
      rw [← pres]
      exact (e _ _).1.mpr h
    · intro i j h
      apply (e _ _).2.mp
      rw [pres]
      exact (e _ _).2.mpr h
  · rintro ⟨m,rfl⟩ i j
    have rot : ∀ (m : Motion) (i j : Town), chord (act m i) (act m j) = chord i j := by
      decide +kernel
    rw [hexSq,hexSq,rot]

def proper (m : Motion) : Prop := m.1.val % 2 = (if m.2 then 1 else 0 : ℕ)

instance (m : Motion) : Decidable (proper m) := by unfold proper; infer_instance

def turns : Finset Motion := Finset.univ.filter proper

def stab (s : Finset Town) := Finset.univ.filter (fun m : Motion => s.image (act m) = s)

/-- By the mirror criterion a form is handed precisely when its stabilizer
consists entirely of proper symmetries. -/
def handed (s : Finset Town) := ∀ m ∈ stab s, proper m

def orbit (group : Finset Motion) (s : Finset Town) :=
  group.image (fun m => s.image (act m))

/-- Equal labels give unordered pairs. Count each orbit as one form. -/
def forms (group : Finset Motion) :=
  ((Finset.univ : Finset Town).powersetCard 2).image (orbit group)

def First : Prop :=
  stab {0,1} = {(0,false),(1,true)} ∧
  (∀ i, act (0,false) i = i) ∧
  (∀ i, act (1,true) i = ![1,0,5,4,3,2] i) ∧
  (∀ i, act (1,true) i ≠ i ∧ act (1,true) (act (1,true) i) = i) ∧
  proper (1,true) ∧ handed {0,1} ∧ ¬ handed {0,2} ∧ ¬ handed {0,3} ∧
  (forms turns).card = 4 ∧ (forms Finset.univ).card = 3

set_option maxHeartbeats 3000000 in
theorem first : First := by
  unfold First handed
  decide +kernel

/-- Distinct labels must be fixed individually. -/
def orderedStab (i j : Town) :=
  Finset.univ.filter (fun m : Motion => act m i = i ∧ act m j = j)

def Second : Prop :=
  orderedStab 0 2 = {(0,false)} ∧ (∀ m ∈ orderedStab 0 2, proper m) ∧
  stab {0,2} = {(0,false), (2,true)} ∧
  (act (2,true) 0 = 2 ∧ act (2,true) 2 = 0 ∧ ¬ proper (2,true)) ∧
  ¬ handed {0,2}

theorem second : Second := by
  unfold Second handed
  decide +kernel


/- Use two horizontal vectors of length a at 60 degrees, and a vertical
vector of length h. The squared horizontal norm in units of a² is
x²+xy+y², and the orientation sign is unchanged by this frame. -/
abbrev P := ℤ × ℤ × ℤ
def prism : Town → P := ![(0,0,1),(1,0,0),(0,1,1),(0,0,0),(1,0,1),(0,1,0)]
def hex : Town → P := ![(1,0,0),(0,1,0),(-1,1,0),(-1,0,0),(0,-1,0),(1,-1,0)]
def norm2 (v : P) := v.1^2 + v.1*v.2.1 + v.2.1^2
def det (u v z : P) :=
  u.1*(v.2.1*z.2.2-v.2.2*z.2.1) - u.2.1*(v.1*z.2.2-v.2.2*z.1) +
  u.2.2*(v.1*z.2.1-v.2.1*z.1)
def orient (f : Town → Town) :=
  det (prism (f 1) - prism (f 3)) (prism (f 5) - prism (f 3)) (prism (f 0) - prism (f 3))

structure Frame where
  o : P
  u : P
  v : P
  z : ℤ

def Frame.move (F : Frame) (x : P) : P :=
  F.o + x.1 • F.u + x.2.1 • F.v + (0,0,x.2.2 * F.z)
def Frame.rigid (F : Frame) : Prop :=
  F.u.2.2 = 0 ∧ F.v.2.2 = 0 ∧ F.z^2 = 1 ∧ norm2 F.u = 1 ∧ norm2 F.v = 1 ∧
  norm2 (F.u - F.v) = 1
instance (F : Frame) : Decidable F.rigid := by unfold Frame.rigid; infer_instance
def Frame.sign (F : Frame) := det F.u F.v (0,0,F.z)
def liftP (m : Motion) : Frame :=
  let f := prism ∘ act m
  ⟨f 3,f 1 - f 3,f 5 - f 3,(f 0).2.2 - (f 3).2.2⟩
def liftH (m : Motion) : Frame :=
  ⟨0,hex (act m 0),hex (act m 1),if m.2 then -1 else 1⟩

lemma rigid_metric (F : Frame) (hf : F.rigid) (a h x y z : ℝ) :
    let X := x * F.u.1 + y * F.v.1
    let Y := x * F.u.2.1 + y * F.v.2.1
    a^2 * (X^2 + X*Y + Y^2) + h^2 * (z * F.z)^2 =
      a^2 * (x^2 + x*y + y^2) + h^2*z^2 := by
  obtain ⟨_,_,hz,hu,hv,hd⟩ := hf
  have rz : (F.z:ℝ)^2 = 1 := by exact_mod_cast hz
  have hnorm (u : P) (e : norm2 u = 1) :
      (u.1:ℝ)^2 + u.1*(u.2.1:ℝ) + (u.2.1:ℝ)^2 = 1 := by unfold norm2 at e; exact_mod_cast e
  have H := hnorm _ hd
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub] at H
  dsimp
  linear_combination a^2*(x^2+x*y) * (hnorm _ hu) + a^2*(y^2+x*y) * (hnorm _ hv)
    - a^2*x*y * H + h^2*z^2 * rz

def Geometry : Prop :=
  (∀ i j, norm2 (prism i - prism j) = (if i.val % 3 = j.val % 3 then 0 else 1) ∧
     ((prism i).2.2 - (prism j).2.2)^2 = (if i.val % 2 = j.val % 2 then 0 else 1) ∧
     norm2 (hex i - hex j) = chord i j) ∧
  orient id = 1 ∧
  ∀ m, (liftP m).rigid ∧ (liftH m).rigid ∧
    (∀ i, (liftP m).move (prism i) = prism (act m i) ∧
          (liftH m).move (hex i) = hex (act m i)) ∧
    (liftH m).sign = 1 ∧ (liftP m).sign = orient (act m) ∧
    orient (act m) = (if proper m then 1 else -1)

set_option maxHeartbeats 4000000 in
lemma geometry : Geometry := by unfold Geometry; decide +kernel

def Model (a h : ℝ) : Prop :=
  Geometry ∧ Function.Injective act ∧
  (∀ f : Town → Town, (∀ i j, distSq a h (f i) (f j) = distSq a h i j) ↔ ∃ m, f = act m) ∧
  (∀ f : Town → Town, (∀ i j, hexSq a (f i) (f j) = hexSq a i j) ↔ ∃ m, f = act m) ∧
  (∀ m, proper m ↔ orient (act m) = 1)

lemma model (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : Model a h := by
  refine ⟨geometry,distinct,motions a h ha hh,hex_motions a ha,fun m => ?_⟩
  rw [(geometry.2.2 m).2.2.2.2.2]
  split <;> simp_all

theorem diagonal (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : Model a h ∧ First :=
  ⟨model a h ha hh, first⟩

theorem mirrors (a h : ℝ) (ha : 0 < a) (hh : 0 < h) : Model a h ∧ Second :=
  ⟨model a h ha hh, second⟩

end Arche.Lessons.Astra.ClaimsDevChemShapesSixAlikeLadenburgsPrism1.Prism
