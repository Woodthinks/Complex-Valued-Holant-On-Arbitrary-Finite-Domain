import Holant.ChannelFlagCount

/-! Combining finitely many weight symmetries without losing any distinction. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Finset
open scoped Classical

variable {K W C D B : Type} {I : W → Type} [Field K] [Fintype D] [Fintype C]
    [∀ v, Fintype (I v)] (pin : (Σ v, I v) ≃ C × Bool)
    (f : Input K D I) (p : C → D → D) (w : B → C → D → ℝ)

theorem joint_weights (fix : ∀ t, Fixed pin f (w t)) (s : Finset B) :
    ∃ z, Fixed pin f z ∧
      ∀ c i j, z c i = z c j ↔ ∀ t ∈ s, w t c i = w t c j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0,?_,by simp⟩
    exact fun v r _ => sum_eq_zero fun i _ => by cases dual pin v i <;> simp [signed]
  | @insert a s _ ih =>
    obtain ⟨z,hz,hs⟩ := ih
    let r := fun (c : C) (i : D) => Classical.choose
      (show ∃ j : D, z c i = z c j from ⟨i,rfl⟩)
    have hr : Separates r z := by
      intro c i j
      have e (k : D) : z c k = z c (r c k) :=
        Classical.choose_spec (show ∃ b : D, z c k = z c b from ⟨k,rfl⟩)
      constructor
      · intro h
        unfold r
        simp only [h]
      intro h
      exact (e i).trans ((congrArg (z c) h).trans (e j).symm)
    obtain ⟨u,hu⟩ := refine_exists r (w a)
    obtain ⟨b,hb⟩ := separate_refinement r hr hu
    refine ⟨fun c i => z c i + b * w a c i,?_,?_⟩
    · intro v x hx
      rw [degree_add pin z (fun c i => b * w a c i),degree_scale,hz v x hx,fix a v x hx]
      simp
    intro c i j
    rw [hb c i j,hu,← hr c i j,hs]
    simp only [Finset.forall_mem_insert,and_comm]

theorem joint_grading [Fintype B] (fix : ∀ t, Fixed pin f (w t))
    (sep : ∀ c i j, (∀ t, w t c i = w t c j) ↔ p c i = p c j) :
    Graded pin p f := by
  obtain ⟨z,hz,hs⟩ := joint_weights pin f w fix univ
  exact ⟨z,fun c i j => (hs c i j).trans (by simp only [mem_univ,forall_true_left,sep c i j]),hz⟩

end Holant.Channel.Filtration.Physical
