import Framework.FillForward
import Framework.RemoveSilent

/-! Separating the two rejection tests and recovering the data instance for general padding lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Filling
open Plans SignLayer OddLift

variable {D R Q V E : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R]
variable (F : Alphabet D) (t : Tags F → ℕ) (e : Index (Option D) R ≃ Q)
variable [Fintype V] [Fintype E] [DecidableEq E]

theorem back_data {l : V → Tags F} (w : Layout (degrees F t) l E)
    {a : E → Bool} (h : Compatible w a) :
    ∃ H : Instance F, H.size ≤ Fintype.card V+Fintype.card E ∧
      (wiring w).eval (weights (raw F.table) t) Empty.elim=Holant.partition H := by
  obtain ⟨u,k⟩ := Plans.remove (erase h) F.table
  refine ⟨Diagram.ofWiring (wiring u),Nat.add_le_add (Fintype.card_subtype_le _) edges,?_⟩
  rw [erased _ _ h,k,Holant.partition,Diagram.eval_ofWiring]

abbrev view (G : Wiring (target F t e).arity V E Empty) :=
  decode (degrees F t) (order F).symm G

def correct (G : Wiring (target F t e).arity V E Empty) : Prop :=
  (∃ a, Compatible (view F t e G) a) ∧ ∃ s, Coloring (wiring (view F t e G)) s

variable [DecidableEq V]
theorem read (G : Wiring (target F t e).arity V E Empty) :
    G.eval (target F t e).entry Empty.elim=
      (multiplicity (wiring (view F t e G)) : ℂ)*
        (wiring (view F t e G)).eval (weights (raw F.table) t) Empty.elim := by
  refine (decoded (degrees F t) (order F).symm G (signed F t e)).trans ?_
  exact evaluate _ e _

theorem rejected (G : Wiring (target F t e).arity V E Empty) (h : ¬ correct F t e G) :
    G.eval (target F t e).entry Empty.elim=0 := by
  rw [read]
  by_cases k : ∃ a, Compatible (view F t e G) a
  · rw [SignLayer.zero _ (fun u => h ⟨k,u⟩),Nat.cast_zero,zero_mul]
  rw [incompatible _ _ k,mul_zero]

theorem accepted (G : Wiring (target F t e).arity V E Empty) (h : correct F t e G) :
    ∃ H : Instance F, H.size ≤ Fintype.card V+Fintype.card E ∧
      G.eval (target F t e).entry Empty.elim=
        (2:ℂ)^(components (wiring (view F t e G)))*Holant.partition H := by
  obtain ⟨⟨a,k⟩,⟨s,b⟩⟩ := h
  obtain ⟨H,t,u⟩ := back_data F t _ k
  refine ⟨H,t,?_⟩
  rw [read,SignLayer.count _ b,Nat.cast_pow,Nat.cast_ofNat,u]

end Holant.Framework.Filling
