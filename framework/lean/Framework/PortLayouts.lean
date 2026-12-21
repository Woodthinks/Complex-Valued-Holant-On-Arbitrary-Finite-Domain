import Framework.BlankPorts
import Framework.SignExpansion

/-! A closed ordered wiring can be specified by its label list and a bijection from the numbered slots to edge ends. Splitting an arity list is just a reordering of slots. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {I V E D : Type} {r t : I → ℕ} {l : V → I}

abbrev Slots (r : I → ℕ) (l : V → I) := Σ v, Fin (r (l v))
abbrev Layout (r : I → ℕ) (l : V → I) (E : Type) := Slots r l ≃ E × Bool

def wiring (p : Layout r l E) : Wiring r V E Empty :=
  ⟨l,p.trans (Equiv.sumEmpty (E × Bool) Empty).symm⟩

theorem layout (G : Wiring r V E Empty) : wiring (r := r) (l := G.label) (Bond.ports G)=G := by
  obtain ⟨u,v⟩ := G
  unfold wiring Bond.ports
  simp
  ext; simp

theorem pins (p : Layout r l E) : Bond.ports (wiring p)=p := by
  ext <;> rfl

theorem at_port (p : Layout r l E) (z : E → D) (v : V) (i : Fin (r (l v))) :
    (wiring p).port z Empty.elim v i=z (p ⟨v,i⟩).1 := rfl

def separate (r t : I → ℕ) (l : V → I) :
    Slots r l ⊕ Slots t l ≃ Slots (r+t) l :=
  (Equiv.sigmaSumDistrib (fun v => Fin (r (l v))) (fun v => Fin (t (l v)))).symm.trans
    (Equiv.sigmaCongrRight fun _ => finSumFinEquiv)

theorem left (v : V) (i : Fin (r (l v))) :
    separate r t l (.inl ⟨v,i⟩)=(⟨v,finSumFinEquiv (.inl i)⟩ : Slots (r+t) l) := rfl

theorem right (v : V) (i : Fin (t (l v))) :
    separate r t l (.inr ⟨v,i⟩)=(⟨v,finSumFinEquiv (.inr i)⟩ : Slots (r+t) l) := rfl

def Colored (p : Layout r l E) (s : V → Bool) :=
  ∀ i : Slots r l, s i.1=(p i).2

theorem proper {p : Layout r l E} {s : V → Bool} (h : Colored p s) :
    SignLayer.Coloring (wiring p) s := by
  intro u
  unfold Realification.owner
  erw [pins,h (p.symm (u,true)),h (p.symm (u,false)),Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem count [Fintype V] [Fintype E] (p : Layout r l E) :
    (∑ v, r (l v))=2*Fintype.card E := by
  simpa [Fintype.card_sigma,mul_comm,Slots] using Fintype.card_congr p

end Holant.Framework.Plans
