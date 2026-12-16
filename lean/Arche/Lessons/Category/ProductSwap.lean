import Arche.Lessons.Category.PairCodes

/-! Smith 40 and 47–48. In the reading, u ≫ p is written p ∘ u. -/
open CategoryTheory Arche.PairCodes
universe u v
namespace Arche.ProductSwap
open Stop

def cue (t : Stop) : Unit ⟶ Stop := ↾(fun _ => t)

/-- Keep the product. Drop just the second equation. -/
theorem leftAlone : Binary left right ∧
    (∃ r s : Unit ⟶ Stop, r () = north ∧ s () = east ∧
     r ≫ left = s ≫ left ∧ r ≠ s) := by
  refine ⟨dial, cue north, cue east, rfl, rfl, rfl, ?_⟩
  intro same
  have wrong : north = east := types_congr_hom same ()
  contradiction

/-- Drop just the first equation instead. -/
theorem rightAlone : Binary left right ∧
    (∃ r s : Unit ⟶ Stop, r () = north ∧ s () = west ∧
     r ≫ right = s ≫ right ∧ r ≠ s) := by
  refine ⟨dial, cue north, cue west, rfl, rfl, rfl, ?_⟩
  intro same
  have wrong : north = west := types_congr_hom same ()
  contradiction

section
variable {C : Type u} [Category.{v} C] {X Y P Q : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ Y} {q₂ : Q ⟶ X}

/-- Smith 48. Each cone is used first to receive and then to recognise its identity. -/
theorem triangles (hp : Binary p₁ p₂) (hq : Binary q₁ q₂) :
    ∃ i : P ≅ Q, i.hom ≫ q₁ = p₂ ∧ i.hom ≫ q₂ = p₁ ∧
      i.inv ≫ p₁ = q₂ ∧ i.inv ≫ p₂ = q₁ ∧
      i.hom ≫ i.inv = 𝟙 P ∧ i.inv ≫ i.hom = 𝟙 Q := by
  obtain ⟨f, ⟨fy, fx⟩, _⟩ := hq P p₂ p₁
  obtain ⟨g, ⟨gx, gy⟩, _⟩ := hp Q q₂ q₁
  have homeP : f ≫ g = 𝟙 P := by
    apply stay hp
    · rw [Category.assoc, gx, fx]
    · rw [Category.assoc, gy, fy]
  have homeQ : g ≫ f = 𝟙 Q := by
    apply stay hq
    · rw [Category.assoc, fy, gy]
    · rw [Category.assoc, fx, gx]
  exact ⟨⟨f, g, homeP, homeQ⟩, fy, fx, gx, gy, homeP, homeQ⟩

/-- Smith 40. Compare over (Y,X) only after reversing the legs at P. -/
theorem reverseCone (hp : Binary p₁ p₂) (hq : Binary q₁ q₂) :
    Binary p₂ p₁ ∧ (∃ h : P ≅ Q, h.hom ≫ q₁ = p₂ ∧ h.hom ≫ q₂ = p₁) ∧
    Nonempty (Q ≅ P) := by
  have reversed : Binary p₂ p₁ := by
    intro S a b
    obtain ⟨u, ⟨one, two⟩, only⟩ := hp S b a
    exact ⟨u, ⟨two, one⟩, fun v hv => only v ⟨hv.2, hv.1⟩⟩
  obtain ⟨h, equations, _⟩ := comparison reversed hq
  exact ⟨reversed, ⟨h, equations⟩, ⟨h.symm⟩⟩

/-- Compare the two forward arrows by what Q can observe. -/
theorem agree (hq : Binary q₁ q₂) (h f : P ⟶ Q) (h₁ : h ≫ q₁ = p₂) (h₂ : h ≫ q₂ = p₁)
    (f₁ : f ≫ q₁ = p₂) (f₂ : f ≫ q₂ = p₁) : h = f :=
  (hq P p₂ p₁).unique ⟨h₁, h₂⟩ ⟨f₁, f₂⟩
end

/-- A desk and a printer. Verify the four readings and follow both sorts of input. -/
theorem rehearsal :
    ∃ (F : (Bool × ℕ) ⟶ (ℕ × Bool)) (G : (ℕ × Bool) ⟶ (Bool × ℕ)),
      (∀ l n, F (l,n) = (n,l)) ∧ (∀ n l, G (n,l) = (l,n)) ∧
      F ≫ ↾Prod.fst = ↾Prod.snd ∧ F ≫ ↾Prod.snd = ↾Prod.fst ∧
      G ≫ ↾Prod.fst = ↾Prod.snd ∧ G ≫ ↾Prod.snd = ↾Prod.fst ∧
      F (true,7) = (7,true) ∧ G (7,true) = (true,7) ∧
      F ≫ G = 𝟙 _ ∧ G ≫ F = 𝟙 _ := by
  let F : (Bool × ℕ) ⟶ (ℕ × Bool) := ↾(fun (l,n) => (n,l))
  let G : (ℕ × Bool) ⟶ (Bool × ℕ) := ↾(fun (n,l) => (l,n))
  refine ⟨F, G, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨l,n⟩
    rfl
  · apply ConcreteCategory.hom_ext
    rintro ⟨n,l⟩
    rfl

/-- Keep the physical dial fixed and reverse the order of the desk's message. -/
theorem desks :
    ∃ old new : Setting ≅ Stop,
      old.hom ≫ left = first ∧ old.hom ≫ right = second ∧
      (∀ s, old.hom s = turn s) ∧ (∀ t, old.inv t = lamps t) ∧
      new.hom ≫ left = second ∧ new.hom ≫ right = first ∧
      new.inv ≫ first = right ∧ new.inv ≫ second = left ∧
      (∀ x y, new.hom (x,y) = turn (y,x)) ∧ (∀ t, new.inv t = (right t, left t)) ∧
      new.hom ≫ new.inv = 𝟙 Setting ∧ new.inv ≫ new.hom = 𝟙 Stop ∧
      old.hom (false,true) = east ∧ new.hom (false,true) = west ∧
      new.hom (true,false) = east ∧ old.hom (true,false) = west ∧
      old.hom ≠ new.hom := by
  obtain ⟨old, ⟨l, r, encode, decode⟩, _⟩ := theatre
  obtain ⟨new, fy, fx, gx, gy, there, back⟩ := triangles switches dial
  have forward : new.hom = ↾(fun s : Setting => turn (s.2, s.1)) :=
    (dial Setting second first).unique ⟨fy, fx⟩ (lookup Setting second first)
  have inverse : new.inv = ↾(fun t : Stop => (right t, left t)) :=
    (switches Stop right left).unique ⟨gx, gy⟩ ⟨rfl, rfl⟩
  have before : old.hom (false,true) = east := encode _
  have after : new.hom (false,true) = west := types_congr_hom forward _
  have cueNow : new.hom (true,false) = east := types_congr_hom forward _
  have wrong : old.hom (true,false) = west := encode _
  refine ⟨old, new, l, r, encode, decode, fy, fx, gx, gy,
    fun x y => types_congr_hom forward (x,y), types_congr_hom inverse,
    there, back, before, after, cueNow, wrong, ?_⟩
  intro same
  have bad : east = west := before.symm.trans ((types_congr_hom same _).trans after)
  contradiction

end Arche.ProductSwap
