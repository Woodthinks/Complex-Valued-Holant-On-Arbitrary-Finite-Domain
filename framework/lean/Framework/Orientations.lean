import Framework.Ends
import Framework.PortLayouts

/-! An assignment of signs to ports is admissible precisely when it arises from a choice of one bit on every edge. Reversing an oriented edge exchanges its two maps. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Bond Structure

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))

def face (s : E → Bool) (p : E × Bool) := s p.1 ^^ p.2

def Proper (a : E × Bool → Bool) : Prop := ∀ e, a (e,true)=(!a (e,false))

omit [Fintype E] [DecidableEq E] in
theorem admissible (a : E × Bool → Bool) : Proper a ↔ ∃! s, face s=a := by
  constructor
  · intro h
    refine ⟨fun e => a (e,false),?_,fun t e => funext fun i => ?_⟩
    · funext ⟨e,b⟩;cases b <;> simp [face,h e]
    simpa [face] using congrFun e (i,false)
  rintro ⟨s,rfl,_⟩
  intro e; simp [face]

def letter (X Y : Matrix D L ℂ) (b : Bool) := if b then Y else X

def swap (s : E → Bool) : E × Bool ≃ E × Bool :=
  Function.Involutive.toPerm (fun p => (p.1,s p.1 ^^ p.2))
    (by rintro ⟨e,b⟩;simp)

def orient (s : E → Bool) := Plans.wiring ((ports G).trans (swap s))

def arrow (M : Matrix D D ℂ) (s : E → Bool) (e : E) := if s e then Mᵀ else M

theorem reorient (s : E → Bool) (M : Matrix D D ℂ) :
    value (weight G f) (arrow M s)=value (weight (orient G s) f) (fun _ => M) := by
  apply Fintype.sum_equiv ((swap s).arrowCongr (Equiv.refl D))
  intro w
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun v _ => ?_
    apply congrArg (f (G.label v))
    funext j
    change w (ports G ⟨v,j⟩)=w ((swap s).symm (swap s (ports G ⟨v,j⟩)))
    rw [Equiv.symm_apply_apply]
  refine Finset.prod_congr rfl fun e _ => ?_
  change arrow M s e (w (e,false)) (w (e,true))=
    M (w (e,s e ^^ false)) (w (e,s e ^^ true))
  cases b : s e <;> simp [arrow,b]

theorem directed (X Y : Matrix D L ℂ) (s : E → Bool) :
    (indexed G).eval (labels G f (letter X Y ∘ face s)) Empty.elim=
      value (weight G f) (arrow (X*Yᵀ) s) := by
  rw [exchange]
  apply congrArg (value (weight G f))
  funext e
  cases t : s e <;> simp [arrow,face,letter,t,Matrix.transpose_mul]

end Holant.Framework.Incidence
