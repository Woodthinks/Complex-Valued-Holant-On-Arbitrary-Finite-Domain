import Framework.BalanceCost
import Framework.OddAlphabet
import Framework.FillForward

/-! Translate a bipartite instance to the odd menu. Matching the blanks, assigning signs and numbering the menu preserve the data value, apart from a known power of two. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Structure Plans SignLayer

variable {D R Q V E : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R] [DecidableEq Q]
variable (F : Alphabet D) (p : ℕ) (e : Index (Option D) R ≃ Q)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem balanced_encoding (a : 0<p) {l : V → F.Label} (w : Layout F.degree l E)
    {s : V → Bool} (h : Colored w s) :
    ∃ (H : Instance (target F p e)) (c : ℕ), H.size ≤ cost p (Fintype.card V) (Fintype.card E) ∧
      c ≤ H.size ∧ Holant.partition H=(2:ℂ)^c * (wiring w).eval F.table Empty.elim := by
  let u := augment (Dummies p F.degree l) w
  have hu : Colored u (sides p F.degree l s) := remains _ w h _
  let b := fill_aux p a h
  let v := matchEnds b
  have hv : Colored v (sides p F.degree l s) := colored_match b
  obtain ⟨H,c,k,hc,y⟩ := Filling.emit F (blanks p F.degree) e (combine u v) (both u v hu hv)
  refine ⟨H,c,k.le.trans (size p w s),hc.trans ((Nat.le_add_right _ _).trans k.ge),?_⟩
  erw [combined u (raw F.table) v,augment_eval] at y
  exact y

end Holant.Framework.OddLift
