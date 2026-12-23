import Arche.Lessons.TypesOfModels.NamedOrders
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-! `x.logic.types.three-models.solution`: exactly three countable models. The theory and its three
kinds of models are in `NamedOrders`, the isomorphisms of cut orders in `Gluing`. -/

namespace Arche.Lessons.TypesOfModels.ThreeModels
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal Gluing NamedOrders
universe w

/-- A countable elementary extension that realises countably many types over finite tuples. -/
lemma realise (M : Theory.ModelType.{0,0,0} Th) [Countable M] {J : Type} [Countable J] {k : J → ℕ}
    (a : ∀ j, Fin (k j) → M) (q : ∀ j, Set (Lan.Formula (Fin (k j) ⊕ Fin 1)))
    (h : ∀ j, Saturated.Solvable (a j) (q j)) :
    ∃ (N : Theory.ModelType.{0,0,0} Th) (f : M ↪ₑ[Lan] N), Countable N ∧
      ∀ j, ∃ y : N, ∀ ψ ∈ q j, ψ.Realize (Sum.elim (f ∘ a j) fun _ => y) := by
  obtain ⟨N,_,f,hf⟩ := Realising.extension Lan M
  have : N ⊨ Th := (f.theory_model_iff Th).mp inferInstance
  have : Infinite N := by
    obtain ⟨_,_⟩ := ordered N
    obtain ⟨_,_,_,mono⟩ := model_iff.mp (inferInstance : N ⊨ Th)
    exact Infinite.of_injective _ mono.injective
  have sol (j) : ∃ y : N, ∀ ψ ∈ q j, ψ.Realize (Sum.elim (f ∘ a j) fun _ => y) := by
    obtain ⟨p,hp,sub⟩ := Saturated.toOver (a j) (h j)
    obtain ⟨b,hb⟩ := hf _ _ p hp
    refine ⟨b 0,fun ψ hψ => ?_⟩
    obtain ⟨φ,hφ,e⟩ := sub ψ hψ
    have := hb φ hφ
    rw [e, Formula.realize_relabel] at this
    convert this using 1
    ext (i|i)
    · rfl
    · exact congrArg b (Subsingleton.elim _ _)
  choose y hy using sol
  obtain ⟨E,hE,cE⟩ := down card_le (Set.range f ∪ Set.range y)
    ((Set.countable_range _).union (Set.countable_range _))
  have : E ⊨ Th := (E.theory_model_iff Th).mpr inferInstance
  let g : M ↪ₑ[Lan] E := ⟨fun x => ⟨f x,hE (.inl ⟨x,rfl⟩)⟩,fun n φ x => by
    rw [← E.subtype.map_formula, ← f.map_formula]; rfl⟩
  refine ⟨ModelType.of Th E,g,cE,fun j => ⟨⟨y j,hE (.inr ⟨j,rfl⟩)⟩,fun ψ hψ => ?_⟩⟩
  refine (E.subtype.map_formula ψ _).mp ?_
  convert hy j ψ hψ using 1
  ext (i|i) <;> rfl

/-- An elementary extension of the third kind: again and again an element is put below. -/
lemma third_extension (M : Theory.ModelType.{0,0,0} Th) [cM : Countable M] (ex : ∃ x : M, Over x) :
    ∃ (N : Theory.ModelType.{0,0,0} Th) (_ : M ↪ₑ[Lan] N), Countable N ∧ Third N := by
  let Stage := {N : Theory.ModelType.{0,0,0} Th // Countable N}
  have next (N : Stage) : ∃ (N' : Stage) (f : N.val ↪ₑ[Lan] N'.val), ∀ x : N.val, Over x →
      ∃ y : N'.val, Over y ∧ Lt y (f x) := by
    have := N.property
    obtain ⟨N',f,c,h⟩ := realise N.val (J := {x : N.val // Over x}) (k := fun _ => 1)
      (fun x _ => x.val) (fun _ => cut (Fin 1)) (fun x => cut_solvable _ fun _ => x.property)
    refine ⟨⟨N',c⟩,f,fun x hx => ?_⟩
    obtain ⟨y,hy⟩ := h ⟨x,hx⟩
    exact ⟨y,fun n => (above_iff n _ y).mp (hy _ (.inl ⟨n,rfl⟩)),
      (below_iff 0 _ y).mp (hy _ (.inr ⟨0,rfl⟩))⟩
  choose N f hf using next
  let G : ℕ → Stage := fun k => Nat.rec ⟨M,cM⟩ (fun _ M => N M) k
  obtain ⟨U,_,g,hg,all⟩ := chain (L := Lan) (G := fun k => (G k).val) fun k => f (G k)
  have : U ⊨ Th := ((g 0).theory_model_iff Th).mp inferInstance
  have : Nonempty U := ⟨g 0 (Classical.arbitrary _)⟩
  have small (k : ℕ) : Countable (G k).val := (G k).property
  refine ⟨ModelType.of Th U,g 0,?_,?_,fun x hx => ?_⟩
  · exact Function.Surjective.countable (f := fun z : Σ k, (G k).val => g z.1 z.2)
      fun y => let ⟨k,x,h⟩ := all y; ⟨⟨k,x⟩,h⟩
  · obtain ⟨x,hx⟩ := ex
    exact ⟨g 0 x,(over_map (g 0).toEmbedding x).mpr hx⟩
  · obtain ⟨k,x,rfl⟩ := all x
    obtain ⟨y,hy,l⟩ := hf (G k) x ((over_map (g k).toEmbedding x).mp hx)
    refine ⟨g (k+1) y,(over_map (g (k+1)).toEmbedding y).mpr hy,?_⟩
    rw [← hg k x]
    exact (lt_map (g (k+1)).toEmbedding y _).mpr l

/-- x.logic.types.three-models.solution, step 4: the third model is `ω`-saturated. -/
theorem third_saturated (M : Theory.ModelType.{0,0,0} Th) [Countable M] (h : Third M) :
    OmegaSaturated Lan M := by
  refine Saturated.saturated_of_solve fun m a q hq => ?_
  -- realise the type by `b` in an extension of the third kind
  obtain ⟨N₀,f₀,_,h₀⟩ := realise M (J := Unit) (k := fun _ => m) (fun _ => a) (fun _ => q) fun _ => hq
  obtain ⟨b₀,hb₀⟩ := h₀ ()
  obtain ⟨N,f₁,_,hN⟩ := third_extension N₀ (by
    obtain ⟨x,hx⟩ := h.1
    exact ⟨f₀ x,(over_map f₀.toEmbedding x).mpr hx⟩)
  let f : M ↪ₑ[Lan] N := f₁.comp f₀
  let b : N := f₁ b₀
  have hb (ψ) (hψ : ψ ∈ q) : ψ.Realize (Sum.elim (f ∘ a) fun _ => b) := by
    have := (f₁.map_formula ψ _).mpr (hb₀ ψ hψ)
    convert this using 1
    ext (i|i) <;> rfl
  obtain ⟨_,_⟩ := ordered M
  obtain ⟨_,_⟩ := ordered N
  obtain ⟨_,_,_,cM⟩ := model_iff.mp M.is_model
  obtain ⟨_,_,_,cN⟩ := model_iff.mp N.is_model
  have fl (x y : M) : f x < f y ↔ x < y := by
    rw [← lt_iff, ← lt_iff]; exact lt_map f.toEmbedding x y
  have fv (n) : f (val n) = val n := val_map f.toEmbedding n
  have old (i j : ℕ ⊕ Fin m) : Sum.elim val (f ∘ a) i < Sum.elim val (f ∘ a) j ↔
      Sum.elim val a i < Sum.elim val a j := by
    have (i : ℕ ⊕ Fin m) : Sum.elim val (f ∘ a) i = f (Sum.elim val a i) := by
      rcases i with i|i
      · exact (fv i).symm
      · rfl
    rw [this, this, fl]
  -- the position of `b` occurs in `M`
  obtain ⟨y,hy⟩ := place_sequence cN cM old b fun _ => .inr (third_iff.mp h)
  -- cut both orders at the names, at `a` and at `b` and `y`
  obtain ⟨e,he,ha⟩ := sequence_names cN cM (a := Sum.elim (f ∘ a) fun _ : Fin 1 => b)
    (b := Sum.elim a fun _ : Fin 1 => y) (by
      rintro (i|i|i) (j|j|j)
      · exact old (.inl i) (.inl j)
      · exact old (.inl i) (.inr j)
      · exact (hy (.inl i)).1
      · exact old (.inr i) (.inl j)
      · exact old (.inr i) (.inr j)
      · exact (hy (.inr i)).1
      · exact (hy (.inl j)).2
      · exact (hy (.inr j)).2
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _))
    (.inr (.inr ⟨third_iff.mp hN,third_iff.mp h⟩))
  refine ⟨y,fun ψ hψ => ?_⟩
  have := (StrongHomClass.realize_formula (isoOf e he) ψ).mpr (hb ψ hψ)
  convert this using 1
  exact funext fun i => (ha i).symm

/-- x.logic.types.three-models.solution, step 4: the other two are not. -/
theorem not_saturated (M : Theory.ModelType.{0,0,0} Th) (h : First M ∨ Second M) :
    ¬ OmegaSaturated Lan M := by
  intro sat
  rcases h with h|⟨e,he,least⟩
  · obtain ⟨y,hy⟩ := Saturated.solve sat (Empty.elim : Empty → M) (cut_solvable _ fun j => j.elim)
    exact h y fun n => (above_iff n _ y).mp (hy _ (.inl ⟨n,rfl⟩))
  · obtain ⟨y,hy⟩ := Saturated.solve sat (fun _ : Unit => e) (cut_solvable _ fun _ => he)
    exact least y (fun n => (above_iff n _ y).mp (hy _ (.inl ⟨n,rfl⟩)))
      ((below_iff () _ y).mp (hy _ (.inr ⟨(),rfl⟩)))

/-- The rational numbers with an increasing sequence of names. -/
lemma rationals (c : ℕ → ℚ) (hc : StrictMono c) : ∃ M : Theory.ModelType.{0,0,0} Th, Countable M ∧
    (First M ↔ ∀ x, ∃ n, x ≤ c n) ∧ (Second M ↔ ∃ e, (∀ n, c n < e) ∧ ∀ x, (∀ n, c n < x) → e ≤ x) ∧
    (Third M ↔ (∃ x, ∀ n, c n < x) ∧ ∀ x, (∀ n, c n < x) → ∃ y, (∀ n, c n < y) ∧ y < x) := by
  let : Language.order.Structure ℚ := orderStructure ℚ
  let := constantsOn.structure c
  have : Lan.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  have hv : (val : ℕ → ℚ) = c := rfl
  have : ℚ ⊨ Th := model_iff.mpr ⟨inferInstance,inferInstance,inferInstance,hc⟩
  have o (x : ℚ) : Over x ↔ ∀ n, c n < x := over_iff
  have l (x y : ℚ) : Lt x y ↔ x < y := lt_iff
  refine ⟨ModelType.of Th ℚ,inferInstanceAs (Countable ℚ),?_,?_,?_⟩
  · change (∀ x : ℚ, ¬ Over x) ↔ _
    simp only [o, not_forall, not_lt]
  · change (∃ e : ℚ, Over e ∧ ∀ x : ℚ, Over x → ¬ Lt x e) ↔ _
    simp only [o, l, not_lt]
  · change ((∃ x : ℚ, Over x) ∧ ∀ x : ℚ, Over x → ∃ y : ℚ, Over y ∧ Lt y x) ↔ _
    simp only [o, l]

/-- x.logic.types.three-models.solution, step 1: all three cases occur, on the rational numbers. -/
theorem occur : ∃ A B C : Theory.ModelType.{0,0,0} Th,
    (Countable A ∧ Countable B ∧ Countable C) ∧ First A ∧ Second B ∧ Third C := by
  obtain ⟨A,cA,hA,_⟩ := rationals (fun n => n) Nat.strictMono_cast
  obtain ⟨B,cB,_,hB,_⟩ := rationals (fun n => -(1 / ((n:ℚ) + 1))) fun m n h => by
    have : (m:ℚ) < n := by exact_mod_cast h
    exact neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  obtain ⟨u,mono,less,lim⟩ := Real.exists_seq_rat_strictMono_tendsto √2
  obtain ⟨C,cC,_,_,hC⟩ := rationals u mono
  refine ⟨A,B,C,⟨cA,cB,cC⟩,hA.mpr exists_nat_ge,hB.mpr ⟨0,fun n => ?_,fun x hx => ?_⟩,hC.mpr ?_⟩
  · have : (0:ℚ) < 1 / ((n:ℚ) + 1) := by positivity
    linarith
  · by_contra neg
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr (not_le.mp neg))
    have := hx n
    linarith
  · -- the elements above all names are those above `√2`
    have up (x : ℚ) : (∀ n, u n < x) ↔ √2 < x := by
      constructor
      · intro h
        have le : √2 ≤ x := le_of_tendsto' lim fun n => by exact_mod_cast (h n).le
        exact lt_of_le_of_ne le fun e => irrational_sqrt_two ⟨x,e.symm⟩
      · intro h n
        exact_mod_cast (less n).trans h
    simp only [up]
    refine ⟨exists_rat_gt _,fun x hx => ?_⟩
    obtain ⟨y,h1,h2⟩ := exists_rat_btwn hx
    exact ⟨y,h1,by exact_mod_cast h2⟩

/-- x.logic.types.three-models.solution, step 3: `T` is complete. -/
theorem complete : Th.IsComplete := by
  obtain ⟨A,_,_,⟨_,_,_⟩,_⟩ := occur
  refine ⟨⟨A⟩,fun σ => ?_⟩
  have pass (τ : Lan.Sentence) (h : A ⊨ τ) : Th ⊨ᵇ τ := by
    refine models_sentence_iff.mpr fun N => ?_
    -- a countable elementary substructure
    have : Infinite N := by
      obtain ⟨_,_⟩ := ordered N
      obtain ⟨_,_,_,mono⟩ := model_iff.mp N.is_model
      exact Infinite.of_injective _ mono.injective
    obtain ⟨E,_,_⟩ := down card_le (∅ : Set N) Set.countable_empty
    have hE : E ⊨ Th := (E.theory_model_iff Th).mpr inferInstance
    obtain ⟨_,_⟩ := ordered A
    obtain ⟨_,_⟩ := ordered E
    exact (E.realize_sentence τ).mp (same_sentence A.is_model hE τ h)
  by_cases h : A ⊨ σ
  · exact .inl (pass σ h)
  · exact .inr (pass σ.not ((Sentence.realize_not _).mpr h))

/-- x.logic.types.three-models.solution. There are exactly three countable models: `A` without an
element above all constants, `B` with a least one, `C` with elements there but no least one. Only `C`
is `ω`-saturated, and the theory is complete. -/
theorem solution : Th.IsComplete ∧ ∃ A B C : Theory.ModelType.{0,0,0} Th,
    (Countable A ∧ Countable B ∧ Countable C) ∧ (First A ∧ Second B ∧ Third C) ∧
    (IsEmpty (A ≃[Lan] B) ∧ IsEmpty (A ≃[Lan] C) ∧ IsEmpty (B ≃[Lan] C)) ∧
    (∀ N : Theory.ModelType.{0,0,w} Th, Countable N →
      Nonempty (N ≃[Lan] A) ∨ Nonempty (N ≃[Lan] B) ∨ Nonempty (N ≃[Lan] C)) ∧
    ¬ OmegaSaturated Lan A ∧ ¬ OmegaSaturated Lan B ∧ OmegaSaturated Lan C := by
  obtain ⟨A,B,C,⟨_,_,_⟩,hA,hB,hC⟩ := occur
  refine ⟨complete,A,B,C,⟨‹_›,‹_›,‹_›⟩,⟨hA,hB,hC⟩,
    ⟨⟨fun e => (distinct e).1 ⟨hA,hB⟩⟩,⟨fun e => (distinct e).2.1 ⟨hA,hC⟩⟩,
      ⟨fun e => (distinct e).2.2 ⟨hB,hC⟩⟩⟩,fun N _ => ?_,
    not_saturated A (.inl hA),not_saturated B (.inr hB),third_saturated C hC⟩
  rcases kinds N with h|h|h
  · exact .inl (isomorphic (.inl ⟨h,hA⟩))
  · exact .inr (.inl (isomorphic (.inr (.inl ⟨h,hB⟩))))
  · exact .inr (.inr (isomorphic (.inr (.inr ⟨h,hC⟩))))

end Arche.Lessons.TypesOfModels.ThreeModels
