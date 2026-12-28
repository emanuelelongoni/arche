import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared

/-! Soundness of the rows. Induction on the tag works for arbitrary
transitive models, even when a purported table uses unconventional codes. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Sound
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

variable {A E U R H Q : ZFSet.{u}} (s : Selectors A E U)

/-- Read any variable of this stack by a definable function of the inputs. -/
def Env {α : Type} (w : (α → A) → E) : Prop :=
  ∀ f : U, DfbF Set.univ (fun v => s.read f (w v))

lemma extend {α : Type} [Finite α] (w : (α → A) → E) (hw : Env s w) :
    Env s (fun v : α ⊕ Unit → A => s.push (v (.inr ())) (w (v ∘ Sum.inl))) := by
  intro f
  rcases s.2.2.2.2.2.2 _ f.property with h|⟨g,hg,h⟩
  · simp_rw [s.top (f := f) h]
    exact DfbF.proj _
  · simp_rw [s.tail (f := ⟨g,hg⟩) (g := f) h]
    apply Set.DefinableFun.comp (f := fun v => s.read ⟨g,hg⟩ (w v))
      (g := fun v : α ⊕ Unit → A => v ∘ Sum.inl) _ (hw _)
    exact fun i => DfbF.proj (Sum.inl i)

def Represents (r : ZFSet.{u}) :=
  ∀ (α : Type) [Finite α] (w : (α → A) → E), Env s w →
    Dfb Set.univ (fun v => (w v).val ∈ r)

lemma ground (h : Grounded A E U R H Q) (t : ZFSet.{u}) :
    ∀ r ∈ R, t ∈ H → pair t r ∈ Q → Represents s r := by
  induction t using ZFSet.inductionOn with
  | h t ih =>
    have earlier (p) (hp : p ∈ R) (he : Earlier H Q t p) : Represents s p := by
      obtain ⟨i,hi,lt,k⟩ := he
      exact ih i lt p hp hi k
    intro r hr ht hq α _ w hw
    rcases h.2 _ hr _ ht hq with b | ⟨f,hf,g,hg,j⟩ | ⟨p,hp,q,hq',i,k,j⟩ | ⟨p,hp,i,j⟩
    · exact (Dfb.const False).congr fun v => iff_false_intro (b _ (w v).property)
    · let F : U := ⟨f,hf⟩
      let G : U := ⟨g,hg⟩
      rcases j with e|m
      · refine (Dfb.eq (hw F) (hw G)).congr (fun v => ?_)
        rw [Subtype.ext_iff]
        exact e _ (w v).property _ (s.read F _).property _ (s.read G _).property
          (s.value F _) (s.value G _)
      · exact (Dfb.mem (hw F) (hw G)).congr fun v =>
          m _ (w v).property _ (s.read F _).property _ (s.read G _).property
            (s.value F _) (s.value G _)
    · exact ((earlier p hp i α w hw).imp (earlier q hq' k α w hw)).congr
        (fun v => j _ (w v).property)
    · refine Dfb.congr (p := fun v => ∀ x : A, (s.push x (w v)).val ∈ p) ?_
        (fun v => s.all_rule j (w v))
      apply Dfb.all
      exact earlier p hp i _ _ (extend s w hw)

include s in
lemma section_def (h : Grounded A E U R H Q) {e : E} {r y : ZFSet.{u}}
    (hr : r ∈ R) (hy : Section A e.val r y) : y ∈ Levels.Def A := by
  obtain ⟨t,ht,hq⟩ := h.1 _ hr
  let w := fun v : Fin 1 → A => s.push (v 0) e
  have hw : Env s w := by
    intro f
    rcases s.2.2.2.2.2.2 _ f.property with k|⟨g,hg,k⟩
    · unfold w
      simp_rw [s.top (f := f) k]
      exact DfbF.proj _
    · unfold w
      simp_rw [s.tail (f := ⟨g,hg⟩) (g := f) k]
      exact DfbF.const (Set.mem_univ _)
  exact Levels.mem_Def.mpr ⟨hy.1,(ground s h t r hr ht hq _ w hw).congr
    fun v => hy.2 _ (v 0).property⟩

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Sound

