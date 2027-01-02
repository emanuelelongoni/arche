import Arche.Lessons.Astra.ClaimsChoice1.Routes
namespace Arche.Lessons.Astra.ClaimsChoice1.Rail
open Set
noncomputable section
open Routes
universe u
inductive V (X : Type u) where
  | capital
  | town (S : Set X) (h : S.Nonempty)
  | stop (S : Set X) (x : X)

open V
variable {X : Type u}

inductive Edge : V X → V X → Prop where
  | out (S x) : Edge capital (stop S x)
  | back (S x) : Edge (stop S x) capital
  | first (S x) (hx : x ∈ S) : Edge (town S ⟨x,hx⟩) (stop S x)
  | last (S x) (hx : x ∈ S) : Edge (stop S x) (town S ⟨x,hx⟩)

lemma linked : Connected (@Edge X) := by
  rintro U ⟨v,hv⟩ close w
  have hc : capital ∈ U := by
    cases v with
    | capital => exact hv
    | stop S x => exact close _ hv _ (.back S x)
    | town S h =>
      obtain ⟨x,hx⟩ := h
      exact close _ (close _ hv _ (.first S x hx)) _ (.back S x)
  cases w with
  | capital => exact hc
  | stop S x => exact close _ hc _ (.out S x)
  | town S h =>
    obtain ⟨x,hx⟩ := h
    exact close _ (close _ hc _ (.out S x)) _ (.last S x hx)

lemma converse (em : ∀ p : Prop, p ∨ ¬p) (span : Span.{u}) : AC.{u} := by
  intro A
  obtain ⟨T,sub,symm,conn,leaf⟩ := span (V A) Edge (by
    intro x y e
    cases e with
    | out => exact .back _ _
    | back => exact .out _ _
    | first _ _ h => exact .last _ _ h
    | last _ _ h => exact .first _ _ h) (by intro x e; cases e) linked
  refine ⟨fun S x => ∃ h, T (town S h) (stop S x) ∧ T (stop S x) capital, ?_⟩
  intro S h
  have existsStop : ∃ x ∈ S, T (town S h) (stop S x) ∧ T (stop S x) capital := by
    rcases em (∃ x ∈ S, T (town S h) (stop S x) ∧ T (stop S x) capital) with yes|no
    · exact yes
    let U : Set (V A) := {v | v = town S h ∨ ∃ x ∈ S, v = stop S x ∧ T (town S h) v}
    have closed : ∀ v ∈ U, ∀ w, T v w → w ∈ U := by
      rintro v (rfl|⟨x,hx,rfl,t⟩) w e
      · have g := sub _ _ e
        cases g with
        | first _ y hy => exact Or.inr ⟨y,hy,rfl,e⟩
      · have g := sub _ _ e
        cases g with
        | back => exact (no ⟨x,hx,t,e⟩).elim
        | last => exact Or.inl rfl
    rcases conn U ⟨_,Or.inl rfl⟩ closed capital with bad|⟨_,_,bad,_⟩ <;> cases bad
  obtain ⟨x,hx,tx,cx⟩ := existsStop
  refine ⟨x,⟨hx,h,tx,cx⟩,?_⟩
  rintro y ⟨_,_,ty,cy⟩
  obtain ⟨v,hv,uniq⟩ := leaf [capital,town S h,stop S x,stop S y] (List.cons_ne_nil _ _)
  let l := [capital,town S h,stop S x,stop S y]
  have mc : capital ∈ l := .head _
  have mt : town S h ∈ l := .tail _ (.head _)
  have mx : stop S x ∈ l := .tail _ (.tail _ (.head _))
  have my : stop S y ∈ l := .tail _ (.tail _ (.tail _ (.head _)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact (V.stop.inj (uniq _ my _ mx (symm _ _ cy) (symm _ _ cx))).2
  · exact (V.stop.inj (uniq _ my _ mx ty tx)).2
  · cases uniq _ mc _ mt cx (symm _ _ tx)
  · cases uniq _ mc _ mt cy (symm _ _ ty)

theorem certificate (em : ∀ p : Prop, p ∨ ¬p) :
    (Span.{u} ↔ AC.{u}) ∧
    ∀ (A : Type u) (G : A → A → Prop) (index : A → ℕ),
      Function.Injective index → (∀ x y, G x y → G y x) → Connected G → ∃ T, Tree G T :=
  ⟨⟨converse em, forward em⟩,fun _ _ index => listed em index⟩

/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Rail.certificate' depends on axioms: [propext] -/
#guard_msgs in #print axioms certificate
end
end Arche.Lessons.Astra.ClaimsChoice1.Rail
