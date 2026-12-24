import Arche.Lessons.Species.BlockCycles

/-! The structures of `F ∘ G` that a permutation fixes, counted with all numberings of the
blocks. -/

namespace Arche.Lessons.Species.Numberings
open Shared Shared.Joyal Operations CycleProducts FixedPairs BlockLists BlockCycles Equiv
  PowerSeries Finset
set_option linter.unusedSectionVars false

variable {F G : Joyal} {l : ℕ} {U : Type} [Finite U] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A block of a partition and the points whose block has the number `i`. -/
def numberedBlock (s : Setoid U) (e : Quotient s ≃ Fin l) (i : Fin l) :
    Block s (e.symm i) ≃ {u // e (Quotient.mk s u) = i} :=
  Equiv.subtypeEquivRight fun u => by rw [Equiv.eq_symm_apply]

/-- Number the blocks: a structure of `F` on the numbers and a family of blocks. -/
def number (x : (comp F G).Str U) (e : Quotient x.1 ≃ Fin l) :
    F.Str (Fin l) × (fam G (Fin l)).Str U :=
  ⟨F.map e x.2.1, ⟨fun u => e (Quotient.mk _ u), fun i => G.map (numberedBlock x.1 e i)
    (x.2.2 (e.symm i))⟩⟩

lemma number_same (x : (comp F G).Str U) (e : Quotient x.1 ≃ Fin l) (i : Fin l) :
    Same Subtype.val Subtype.val (x.2.2 (e.symm i)) ((number x e).2.2 i) := same_map _ fun _ => rfl

/-- The structures on equal blocks. -/
lemma block_same (x : (comp F G).Str U) {q r : Quotient x.1} (h : q = r) :
    Same Subtype.val Subtype.val (x.2.2 q) (x.2.2 r) := by
  subst h
  exact ⟨Equiv.refl _, fun _ => rfl, G.map_id _⟩

lemma number_eq {x y : (comp F G).Str U} {e : Quotient x.1 ≃ Fin l} {f : Quotient y.1 ≃ Fin l}
    (h : number x e = number y f) :
    x = y ∧ ∀ u, e (Quotient.mk _ u) = f (Quotient.mk _ u) := by
  have place (u : U) : e (Quotient.mk _ u) = f (Quotient.mk _ u) :=
    congrFun (congrArg (fun z => z.2.1) h) u
  have rel : x.1 = y.1 := Setoid.ext fun u v => by
    rw [← Quotient.eq (r := x.1), ← Quotient.eq (r := y.1), ← e.apply_eq_iff_eq,
      ← f.apply_eq_iff_eq, place, place]
  refine ⟨comp_ext rel ?_ fun u => ?_, place⟩
  · refine (F.mapEquiv f).injective (Eq.trans ?_ (congrArg Prod.fst h))
    refine (F.map_comp _ _ _).symm.trans (F.map_eq_map (fun q => ?_) _)
    induction q using Quotient.inductionOn with
    | _ u => exact (place u).symm
  · refine Same.eq (φ := Subtype.val) Subtype.val_injective (Same.trans (same_map
      (φ := Subtype.val) (φ' := Subtype.val) _ fun _ => rfl).symm ?_)
    refine (block_same x (e.symm_apply_apply _).symm).trans ((number_same x e _).trans ?_)
    refine (fam_same (congrArg Prod.snd h) (place u)).trans ((number_same y f _).symm.trans ?_)
    exact block_same y (f.symm_apply_apply _)

/-- Every family of nonempty blocks comes from a numbering. -/
lemma number_surjective (a : F.Str (Fin l)) (t : (fam G (Fin l)).Str U)
    (ht : Function.Surjective t.1) :
    ∃ (x : (comp F G).Str U) (e : Quotient x.1 ≃ Fin l), number x e = (a, t) := by
  let s : Setoid U := Setoid.ker t.1
  let e : Quotient s ≃ Fin l := Equiv.ofBijective (Quotient.lift t.1 fun _ _ h => h)
    ⟨by rintro ⟨u⟩ ⟨v⟩ h; exact Quotient.sound h, fun i => (ht i).imp' (Quotient.mk s) fun _ h => h⟩
  have he (u : U) : e (Quotient.mk s u) = t.1 u := rfl
  let block (q : Quotient s) : {u // t.1 u = e q} ≃ Block s q :=
    Equiv.subtypeEquivRight fun u => by rw [← he, e.apply_eq_iff_eq]
  let x : (comp F G).Str U := ⟨s, F.map e.symm a, fun q => G.map (block q) (t.2 (e q))⟩
  refine ⟨x, e, Prod.ext (F.map_map_symm e a) (fam_ext rfl fun i => ?_)⟩
  refine (number_same x e i).symm.trans (Same.trans (same_map (block _) fun _ => rfl).symm ?_)
  exact fam_same rfl (e.apply_symm_apply i)

lemma comp_map_same (σ : Perm U) (x : (comp F G).Str U) (q : Quotient (moveSetoid σ x.1)) :
    Same (fun u => σ u.1) Subtype.val (x.2.2 ((blocks σ x.1).symm q))
      (((comp F G).map σ x).2.2 q) :=
  same_map (φ' := Subtype.val) (onBlock σ x.1 q) fun _ => rfl

lemma number_congr {x y : (comp F G).Str U} (h : x = y) (f : Quotient y.1 ≃ Fin l)
    (c : Quotient x.1 ≃ Quotient y.1) (hc : ∀ u, c (Quotient.mk _ u) = Quotient.mk _ u) :
    number x (c.trans f) = number y f := by
  subst h
  obtain rfl : c = Equiv.refl _ := Equiv.ext fun q => q.inductionOn hc
  rfl

/-- Equal structures with equal numberings. -/
lemma numbered_ext {P : (comp F G).Str U → Prop}
    {p q : Σ x : {x : (comp F G).Str U // P x}, Quotient x.1.1 ≃ Fin l} (h : p.1.1 = q.1.1)
    (h' : ∀ u, p.2 (Quotient.mk _ u) = q.2 (Quotient.mk _ u)) : p = q := by
  obtain ⟨⟨x, hx⟩, e⟩ := p
  obtain ⟨⟨y, hy⟩, f⟩ := q
  obtain rfl : x = y := h
  exact congrArg (Sigma.mk _) (Equiv.ext fun q => q.inductionOn h')

/-- Move the points by `σ` and the numbers by `ρ`. -/
lemma number_map (σ : Perm U) (ρ : Perm (Fin l)) (x : (comp F G).Str U)
    (e : Quotient x.1 ≃ Fin l) :
    number ((comp F G).map σ x) (((blocks σ x.1).symm.trans e).trans ρ) =
      (F.map ρ (number x e).1, relabelFun ρ ((fam G (Fin l)).map σ (number x e).2)) := by
  refine Prod.ext ?_ (fam_ext rfl fun i => ?_)
  · refine (F.map_comp _ _ _).symm.trans (Eq.trans (F.map_eq_map (fun q => ?_) _)
      (F.map_comp _ _ _))
    change ρ (e ((blocks σ x.1).symm (blocks σ x.1 q))) = ρ (e q)
    rw [Equiv.symm_apply_apply]
  · refine (number_same _ _ i).symm.trans (Same.trans ?_ (relabel_same ρ _ i))
    refine Same.trans ?_ (fam_map σ _ _)
    refine Same.trans ?_ ((number_same x e _).comp σ)
    exact (comp_map_same σ x _).symm.trans ((block_same x
      ((blocks σ x.1).symm_apply_apply _)).comp σ)

/-- The blocks of a family are not empty, since `G` has no structure on the empty set. -/
lemma place_surjective (h₀ : G.count 0 = 0) (t : (fam G (Fin l)).Str U) :
    Function.Surjective t.1 := by
  intro i
  by_contra h
  have : IsEmpty {u // t.1 u = i} := ⟨fun u => h ⟨u, u.2⟩⟩
  have c := G.card_str {u // t.1 u = i}
  rw [Nat.card_eq_zero.mpr (Or.inl this), h₀] at c
  exact (Finite.card_eq_zero_iff.mp c).false (t.2 i)

/-- Step 4, for one `σ` and `l` blocks. A fixed structure of `F ∘ G` with a numbering of its
blocks is a permutation `ρ` of the numbers, a structure of `F` that `ρ` fixes, and a family of
blocks with structures that `σ` permutes as `ρ` permutes the numbers. -/
lemma card_numbered (h₀ : G.count 0 = 0) (σ : Perm U) :
    Nat.card (Σ x : {x : (comp F G).Str U // (comp F G).map σ x = x}, Quotient x.1.1 ≃ Fin l) =
      ∑ᶠ ρ : Perm (Fin l), Nat.card {a : F.Str (Fin l) // F.map ρ a = a} *
        Nat.card {t : (fam G (Fin l)).Str U //
          relabelFun ρ ((fam G (Fin l)).map σ t) = t} := by
  classical
  have := Fintype.ofFinite (Perm (Fin l))
  simp_rw [← Nat.card_prod]
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  symm
  have back (a : F.Str (Fin l)) (t : (fam G (Fin l)).Str U) :=
    number_surjective a t (place_surjective h₀ t)
  choose x e hx using back
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨⟨x p.2.1 p.2.2, ?_⟩, e p.2.1 p.2.2⟩)
    ⟨?_, ?_⟩)
  · obtain ⟨ρ, ⟨a, ha⟩, ⟨t, ht⟩⟩ := p
    refine (number_eq (f := e a t) ((number_map σ ρ (x a t) (e a t)).trans ?_)).1
    rw [hx, ha, ht]
  · rintro ⟨ρ, ⟨a, ha⟩, ⟨t, ht⟩⟩ ⟨ρ', ⟨a', ha'⟩, ⟨t', ht'⟩⟩ h
    have h' : (a, t) = (a', t') := by
      rw [← hx a t, ← hx a' t']
      exact congrArg (fun p : Σ x : {x : (comp F G).Str U // (comp F G).map σ x = x},
        Quotient x.1.1 ≃ Fin l => number p.1.1 p.2) h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    obtain rfl : ρ = ρ' := by
      ext i
      obtain ⟨u, rfl⟩ := place_surjective h₀ t i
      have p₁ := congrFun (congrArg Sigma.fst ht) (σ u)
      have p₂ := congrFun (congrArg Sigma.fst ht') (σ u)
      have p := p₁.trans p₂.symm
      change ρ (t.1 (σ.symm (σ u))) = ρ' (t.1 (σ.symm (σ u))) at p
      rw [Equiv.symm_apply_apply] at p
      rw [p]
    rfl
  · rintro ⟨⟨y, hy⟩, f⟩
    let c : Quotient ((comp F G).map σ y).1 ≃ Quotient y.1 :=
      Quotient.congrRight fun u v => by rw [hy]
    let ρ : Perm (Fin l) := ((f.symm.trans (blocks σ y.1)).trans c).trans f
    have key : number ((comp F G).map σ y) (((blocks σ y.1).symm.trans f).trans ρ) = number y f := by
      have : ((blocks σ y.1).symm.trans f).trans ρ = c.trans f := Equiv.ext fun q => by
        change f (c (blocks σ y.1 (f.symm (f ((blocks σ y.1).symm q))))) = f (c q)
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rw [this]
      exact number_congr hy f c fun _ => rfl
    rw [number_map] at key
    refine ⟨⟨ρ, ⟨(number y f).1, congrArg Prod.fst key⟩, ⟨(number y f).2, congrArg Prod.snd key⟩⟩, ?_⟩
    have := number_eq (hx (number y f).1 (number y f).2)
    exact numbered_ext this.1 this.2

lemma coeff_fixedSeries {H : Joyal} (θ : Iso H H) (g : ℕ+ → R) (n : ℕ) :
    coeff n (fixedSeries H θ g) = invFact R n * ∑ᶠ σ : Perm (Fin n),
      cycleProd g σ * (Nat.card {a : H.Str (Fin n) // θ.app _ (H.map σ a) = a} : R) := by
  rw [fixedSeries, series, coeff_mk, total_fixed]

/-- Step 4. The series of `F ∘ G`: number the `l` blocks in all `l!` ways. -/
theorem coeff_comp (h₀ : G.count 0 = 0) (g : ℕ+ → R) (n : ℕ) :
    coeff n (fixedSeries (comp F G) (Iso.refl _) g) =
      ∑ l ∈ range (n + 1), invFact R l * ∑ᶠ ρ : Perm (Fin l),
        (Nat.card {a : F.Str (Fin l) // F.map ρ a = a} : R) *
          coeff n (cycleProd (spreadSeries G g) ρ) := by
  classical
  have fixes (σ : Perm (Fin n)) :
      (Nat.card {x : (comp F G).Str (Fin n) // (comp F G).map σ x = x} : R) =
        ∑ l ∈ range (n + 1), invFact R l * ∑ᶠ ρ : Perm (Fin l),
          (Nat.card {a : F.Str (Fin l) // F.map ρ a = a} : R) *
            (Nat.card {t : (fam G (Fin l)).Str (Fin n) //
              relabelFun ρ ((fam G (Fin l)).map σ t) = t} : R) := by
    have := Fintype.ofFinite {x : (comp F G).Str (Fin n) // (comp F G).map σ x = x}
    have h (l : ℕ) : (∑ᶠ ρ : Perm (Fin l), (Nat.card {a : F.Str (Fin l) // F.map ρ a = a} : R) *
        (Nat.card {t : (fam G (Fin l)).Str (Fin n) //
          relabelFun ρ ((fam G (Fin l)).map σ t) = t} : R)) =
        ∑ x : {x : (comp F G).Str (Fin n) // (comp F G).map σ x = x},
          (Nat.card (Quotient x.1.1 ≃ Fin l) : R) := by
      have c := card_numbered (F := F) (l := l) h₀ σ
      rw [Nat.card_sigma, finsum_eq_sum_of_fintype] at c
      rw [finsum_eq_sum_of_fintype]
      have c' := congrArg (Nat.cast : ℕ → R) c
      push_cast at c'
      exact c'.symm
    simp_rw [h, Finset.mul_sum]
    rw [sum_comm, sum_congr rfl fun x _ => (sum_congr rfl fun l _ => by rw [mul_one]).trans
      (sum_numberings (R := R) x.1.1 (fun _ => 1) n (by simp)), Finset.sum_const, nsmul_one,
      Finset.card_univ, Nat.card_eq_fintype_card]
  have series_block (l : ℕ) (ρ : Perm (Fin l)) : coeff n (cycleProd (spreadSeries G g) ρ) =
      invFact R n * ∑ᶠ σ : Perm (Fin n), cycleProd g σ * (Nat.card {t : (fam G (Fin l)).Str (Fin n) //
        relabelFun ρ ((fam G (Fin l)).map σ t) = t} : R) := by
    rw [← blockSeries_eq g _ ρ rfl]
    exact coeff_fixedSeries _ g n
  rw [coeff_fixedSeries]
  change _ * ∑ᶠ σ : Perm (Fin n), cycleProd g σ *
    (Nat.card {x : (comp F G).Str (Fin n) // (comp F G).map σ x = x} : R) = _
  simp_rw [fixes, series_block]
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun ρ _ => sum_congr rfl fun σ _ => by ring

end Arche.Lessons.Species.Numberings
