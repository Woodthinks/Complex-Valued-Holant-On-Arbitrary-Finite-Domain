import Framework.BalancedEncoding
import Framework.FillReverse

/-! The inverse on the listed menu uses two structural tests. In the compatible case the subgraph on data edges and non-dummy vertices supplies the single required original instance. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Plans SignLayer

variable {D R Q V E : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R]
variable (F : Alphabet D) (p : ℕ) (e : Index (Option D) R ≃ Q)
variable [Fintype V] [Fintype E] [DecidableEq E]

abbrev view (G : Wiring (target F p e).arity V E Empty) :=
  decode (arities F p) (order F).symm G

def correct (G : Wiring (target F p e).arity V E Empty) : Prop :=
  (∃ a, Compatible (view F p e G) a) ∧ ∃ s, Coloring (wiring (view F p e G)) s

variable [DecidableEq V]
theorem rejected (G : Wiring (target F p e).arity V E Empty) (h : ¬ correct F p e G) :
    G.eval (target F p e).entry Empty.elim=0 :=
  Filling.rejected F (blanks p F.degree) e G h

theorem accepted (G : Wiring (target F p e).arity V E Empty) (h : correct F p e G) :
    ∃ H : Instance F, H.size ≤ Fintype.card V+Fintype.card E ∧
      G.eval (target F p e).entry Empty.elim=
        (2:ℂ)^(components (wiring (view F p e G)))*Holant.partition H :=
  Filling.accepted F (blanks p F.degree) e G h

end Holant.Framework.OddLift
