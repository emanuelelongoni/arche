import Arche.Lessons.Undecidable.CollapsingGroup
import Arche.Lessons.Undecidable.NovikovBoone

/-! Step 5 of grp.undecidable.adian-rabin.proof: the decision. -/
namespace Arche.Lessons.Undecidable.AdianRabin
open Shared CollapsingGroup

/-! ### Generators and relations of a free product -/
section join
variable (p q : Code)

/-- The generators and relations of the free product of two groups. -/
def join : Code := (p.1 + q.1, p.2 ++ q.2.map (shift p.1))

variable {p q}

lemma join_wf (hp : WF p) (hq : WF q) : WF (join p q) := by
  intro r hr l hl
  rcases List.mem_append.mp hr with hr | hr
  · have := hp r hr l hl; simp only [join]; omega
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    have := hq r hr' a ha; simp only [join]; omega

lemma ev_one {H : Type*} [Group H] {e : ℕ → H} (w : Word) (h : ∀ l ∈ w, e l.1 = 1) :
    ev e w = 1 := by
  rw [ev_congr w (e' := fun _ => 1) h]
  induction w with
  | nil => rfl
  | cons l w ih => rw [ev_cons, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]; simp

def inl (hp : WF p) : Grp p →* Grp (join p q) :=
  lift p (fun i => if i < p.1 then gen (join p q) i else 1) (fun i hi => ite_eq_right (by omega))
    (by
      intro r hr
      rw [ev_congr r (e' := gen (join p q)) (fun l hl => ite_eq_left (hp r hr l hl))]
      exact relation _ (List.mem_append_left _ hr))

lemma inl_gen (hp : WF p) {i : ℕ} (hi : i < p.1) :
    inl (q := q) hp (gen p i) = gen (join p q) i := by simp [inl, hi]

def inr : Grp q →* Grp (join p q) :=
  lift q (fun i => gen (join p q) (i + p.1))
    (fun i hi => gen_big _ (by simp only [join]; omega)) (by
      intro r hr
      rw [← ev_shift]
      exact relation _ (List.mem_append_right _ (List.mem_map_of_mem hr)))

lemma inr_gen (i : ℕ) : inr (p := p) (gen q i) = gen (join p q) (i + p.1) := by simp [inr]

/-- The homomorphism that sends the second factor to `1`. -/
def outl : Grp (join p q) →* Grp p :=
  lift _ (gen p) (fun i hi => gen_big _ (by simp only [join] at hi; omega)) (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact relation _ hr
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr
      rw [ev_shift]
      exact ev_one r fun l _ => gen_big _ (by omega))

/-- The homomorphism that sends the first factor to `1`. -/
def outr (hp : WF p) : Grp (join p q) →* Grp q :=
  lift _ (fun i => if i < p.1 then 1 else gen q (i - p.1)) (fun i hi => by
      simp only [join] at hi
      rw [ite_eq_right (by omega)]; exact gen_big _ (by omega)) (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ev_one r fun l hl => ite_eq_left (hp r hr l hl)
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
      rw [ev_shift]
      simpa using relation q hr')

lemma inl_injective (hp : WF p) : Function.Injective (inl (q := q) hp) := by
  have : (outl (q := q)).comp (inl hp) = MonoidHom.id _ := hom_ext fun i hi => by
    simp [inl_gen hp hi, outl]
  exact Function.LeftInverse.injective (g := outl) (DFunLike.congr_fun this)

lemma inr_injective (hp : WF p) : Function.Injective (inr (p := p) (q := q)) := by
  have : (outr hp).comp (inr (q := q)) = MonoidHom.id _ := hom_ext fun i hi => by
    simp [inr_gen, outr]
  exact Function.LeftInverse.injective (g := outr hp) (DFunLike.congr_fun this)

/-- A trivial factor can be left out. -/
lemma join_trivial (hp : WF p) [Subsingleton (Grp q)] : Nonempty (Grp p ≃* Grp (join p q)) := by
  refine ⟨MulEquiv.ofBijective (inl hp) ⟨inl_injective hp, ?_⟩⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← generated, Subgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩
  by_cases h : i < p.1
  · exact ⟨_, inl_gen hp h⟩
  · refine ⟨1, ?_⟩
    have := inr_gen (p := p) (q := q) (i - p.1)
    rw [Subsingleton.elim (gen q (i - p.1)) 1, map_one, Nat.sub_add_cancel (by omega)] at this
    rw [map_one, this]
end join

/-! ### A program writes down the generators and relations of `G₊ * D_w` -/
lemma computable_shift (k : ℕ) : Computable (shift k) := by
  apply Primrec.to_comp
  exact Primrec.list_map Primrec.id
    ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const k)).pair
      (Primrec.snd.comp Primrec.snd)).to₂

lemma computable_group (p q : Code) : Computable fun w => join p (D q w) := by
  let k := p.1
  have app : Computable₂ fun a b : Word => a ++ b := Primrec.list_append.to_comp
  have h3 : Computable (rel₃ q.1) := by
    unfold rel₃
    exact app.comp (app.comp (app.comp (app.comp (app.comp (app.comp (Computable.const _)
      Computable.id) (Computable.const _)) computable_inv) (Computable.const _))
      (Computable.const _)) (Computable.const _)
  have : Computable fun w => ((p.1 + (q.1 + 3),
      (p.2 ++ q.2.map (shift k) ++ [shift k (rel₁ q.1), shift k (rel₂ q.1)]) ++
        (shift k (rel₃ q.1 w) :: ((List.range q.1).map (rel₄ q.1)).map (shift k))) : Code) :=
    (Computable.const _).pair (Primrec.list_append.to_comp.comp (Computable.const _)
      (Computable.list_cons.comp ((computable_shift k).comp h3) (Computable.const _)))
  refine this.of_eq fun w => ?_
  simp [join, D, k]

/-! ### Markov properties -/
/-- A Markov property of finitely presented groups: it is preserved by isomorphisms, some finitely
presented group `G₊` has it, and some finitely presented group `G₋` is not isomorphic to a subgroup
of a finitely presented group that has it. -/
def Markov (E : ∀ (G : Type) [Group G], Prop) : Prop :=
  (∀ (G H : Type) [Group G] [Group H] [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H],
    Nonempty (G ≃* H) → E G → E H) ∧
  (∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ E G) ∧
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
    ∀ (H : Type) [Group H] [Group.IsFinitelyPresented H], E H →
      ¬ ∃ f : G →* H, Function.Injective f

/-- Some program decides for each list of generators and relations whether the group that it defines
has the property. -/
def Recognisable (E : ∀ (G : Type) [Group G], Prop) : Prop :=
  ∃ d : Code → Bool, Computable d ∧ ∀ p, WF p → (d p = true ↔ E (Grp p))

/-- Step 5 for a given group `U` with an undecidable word problem. -/
theorem decision (U : Code) (hU : WF U) (undecidable : ¬ WordProblemDecidable U)
    (E : ∀ (G : Type) [Group G], Prop) (hE : Markov E) : ¬ Recognisable E := by
  rintro ⟨d, hd, hdE⟩
  obtain ⟨iso, ⟨G₁, _, _, h₁⟩, G₂, _, _, h₂⟩ := hE
  obtain ⟨p, hp, ⟨f⟩⟩ := exists_code G₁
  obtain ⟨q, hq, ⟨f'⟩⟩ := exists_code G₂
  let C := join U q
  have hC : WF C := join_wf hU hq
  refine undecidable ⟨fun w => d (join p (D C w)), hd.comp (computable_group p C), fun w hw => ?_⟩
  have hw' : ∀ l ∈ w, l.1 < C.1 := fun l hl => (hw l hl).trans_le (Nat.le_add_right _ _)
  have value : inl hU (ev (gen U) w) = ev (gen C) w := by
    rw [map_ev]; exact ev_congr w fun l hl => inl_gen hU (hw l hl)
  rw [hdE _ (join_wf hp (D_wf hC hw'))]
  constructor
  · intro h
    by_contra hne
    have hne' : ev (gen C) w ≠ 1 := by
      rw [← value, ← map_one (inl (q := q) hU)]
      exact fun e => hne (inl_injective hU e)
    exact h₂ _ h ⟨((inr (p := p)).comp (nat C hC w)).comp (inr.comp f'.toMonoidHom),
      ((inr_injective hp).comp (embeds C hC w hw' hne')).comp ((inr_injective hU).comp f'.injective)⟩
  · intro h
    have h' : ev (gen C) w = 1 := by rw [← value, h, map_one]
    have := trivial C hC w hw' h'
    obtain ⟨j⟩ := join_trivial (q := D C w) hp
    exact iso _ _ ⟨f.trans j⟩ h₁

/-- Being trivial is a Markov property, with `G₊ = 1` and `G₋ = ℤ/2`. -/
lemma markov_trivial : Markov fun G _ => Subsingleton G := by
  refine ⟨fun G H _ _ _ _ ⟨e⟩ _ => e.symm.injective.subsingleton,
    ⟨Multiplicative (ZMod 1), inferInstance, inferInstance, inferInstanceAs (Subsingleton (ZMod 1))⟩,
    Multiplicative (ZMod 2), inferInstance, inferInstance, ?_⟩
  rintro H _ _ hH ⟨f, hf⟩
  have := hf.subsingleton
  exact absurd (this.elim (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 0)) (by decide)

/-- If a program could compare two lists, it could compare a list with the empty list. -/
lemma isomorphism (d : Code × Code → Bool) (hd : Computable d)
    (h : ∀ p q, WF p → WF q → (d (p, q) = true ↔ Nonempty (Grp p ≃* Grp q))) :
    Recognisable fun G _ => Subsingleton G := by
  have h0 : Subsingleton (Grp (0, [])) := by
    have : (⊤ : Subgroup (Grp (0, []))) = ⊥ := by
      rw [← generated, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact absurd hi (Nat.not_lt_zero i)
    exact Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top this.symm)
  refine ⟨fun p => d (p, (0, [])), hd.comp (Computable.id.pair (Computable.const _)), fun p hp => ?_⟩
  rw [h p (0, []) hp (by simp [WF])]
  constructor
  · rintro ⟨e⟩; exact e.injective.subsingleton
  · intro _
    exact ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => (mul_one 1).symm⟩⟩

/-- grp.undecidable.adian-rabin.proof. For a Markov property no program decides for each finite list
of generators and relations whether the group that it defines has the property. In particular no
program recognises the trivial group, and no program decides whether two lists define isomorphic
groups. -/
theorem adianRabin :
    (∀ E : ∀ (G : Type) [Group G], Prop, Markov E → ¬ Recognisable E) ∧
    (¬ Recognisable fun G _ => Subsingleton G) ∧
    ¬ ∃ d : Code × Code → Bool, Computable d ∧
      ∀ p q, WF p → WF q → (d (p, q) = true ↔ Nonempty (Grp p ≃* Grp q)) := by
  obtain ⟨U, hU, undecidable⟩ := NovikovBoone.novikovBoone
  have first := decision U hU undecidable
  exact ⟨first, first _ markov_trivial,
    fun ⟨d, hd, h⟩ => first _ markov_trivial (isomorphism d hd h)⟩

end Arche.Lessons.Undecidable.AdianRabin
