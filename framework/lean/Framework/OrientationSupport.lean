import Framework.TwoHalves
import Framework.Connected

/-! Using the support of the transformed tables alone prunes the expansion. For complementary local patterns on a connected graph two surviving choices differ by a single global flip. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Bond Structure Realification

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))
variable (X Y : Matrix D L ℂ)

def Live (s : E → Bool) := ∀ v, labels G f (letter X Y ∘ face s) v ≠ 0

def Alternatives := ∀ i (a b : Fin (r i) → Bool),
  localize (f i) (letter X Y ∘ a) ≠ 0 →
  localize (f i) (letter X Y ∘ b) ≠ 0 →
  ∃ t : Bool, ∀ j, (a j ^^ b j)=t

theorem inactive {s : E → Bool} (h : ¬Live G f X Y s) : piece G f X Y s=0 := by
  unfold Live at h
  obtain ⟨v,t⟩ := not_forall.mp h
  have z := not_not.mp t
  apply Finset.sum_eq_zero
  intro y _
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  exact congrFun z _

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype L] in
theorem compare (c : Connected G) (h : Alternatives f X Y) {s t : E → Bool}
    (a : Live G f X Y s) (b : Live G f X Y t) :
    t=s ∨ t=opposite s := by
  have site (v : V) : ∃ u : Bool, ∀ j,
      (face s (ports G ⟨v,j⟩) ^^ face t (ports G ⟨v,j⟩))=u :=
    h (G.label v) (fun j => face s (ports G ⟨v,j⟩)) (fun j => face t (ports G ⟨v,j⟩)) (a v) (b v)
  choose u hu using site
  have g (p : E × Bool) : (s p.1 ^^ t p.1)=u (owner G p) := by
    have q := hu ((ports G).symm p).1 ((ports G).symm p).2
    rw [Sigma.eta,Equiv.apply_symm_apply] at q
    rcases p with ⟨i,_|_⟩ <;> simpa [face,owner] using q
  obtain ⟨m,r⟩ := c u (fun e => (g (e,true)).symm.trans (g (e,false)))
  have q (i : E) : (s i ^^ t i)=m := (g (i,false)).trans (r _)
  cases m
  · left;funext i
    exact (show ∀ a b : Bool, (a ^^ b)=false → b=a by decide) _ _ (q i)
  right;funext i
  exact (show ∀ a b : Bool, (a ^^ b)=true → b=(!a) by decide) _ _ (q i)

end Holant.Framework.Incidence
