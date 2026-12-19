import Holant.ChannelFlagClosed
import Holant.ChannelFlagDiamond
import Holant.ChannelFlagFrozen
import Holant.ChannelFlagIteration

/-!
# Orbit reduction over the residue field

Starting with the whole space on each edge, the finite LP iteration
reaches a tensor with no proper same-field one-parameter limit.
Every trajectory of the iteration has the same endpoint up to the
edge group. The initial labels can also be any separating grading.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


open Oracle

variable [Fintype W] [Fintype C] [DecidableEq C]
  {f t : Input K D I} {q : C → D → D} {n : ℕ}

theorem step_pack (h : Step pin p f q t) : Packed.Step (pack pin f) (pack pin t) := by
  obtain ⟨g,w,_,_,hs,_,rfl,_⟩ := h
  refine ⟨g,w,?_,?_⟩
  · rw [← pack_act]
    exact pack_safe _ hs
  · rw [← pack_act,pack_grade pin hs]

theorem path_pack (h : Path pin p f q t n) : Packed.Below (pack pin f) (pack pin t) := by
  induction h with
  | done => exact .refl
  | next h _ ih => exact .head (step_pack _ _ h) ih

theorem output (h : Graded pin p f) (ht : Terminal pin p f) : Packed.Closed (pack pin f) := by
  by_cases hn : pack pin f = 0
  · rw [hn]
    exact Packed.closed_zero
  · exact Packed.closed_of_terminal (pack_graded pin p h) (packed_terminal pin p ht hn)

theorem output_unique (h : Graded pin p f) (hp : Path pin p f q t n) (ht : Terminal pin q t)
    {r : C → D → D} {u : Input K D I} {m : ℕ}
    (hp' : Path pin p f r u m) (hu : Terminal pin r u) :
    Packed.Orbit (pack pin t) (pack pin u) :=
  Packed.unique (path_pack pin p hp) (path_pack pin p hp')
    (output pin q (hp.grading h) ht) (output pin r (hp'.grading h) hu)

theorem residue [Fintype K] (s : LP.Solver) (i : D) (f : Input K D I) :
    ∃ q t n, Path pin (fun _ _ => i) f q t n ∧
      n ≤ Fintype.card C * Fintype.card D ^ 2 * (Fintype.card (Cells D I) + 1) +
        Fintype.card (Cells D I) ∧
      Packed.Below (pack pin f) (pack pin t) ∧ Packed.Closed (pack pin t) := by
  obtain ⟨q,t,n,hp,hn,hg,ht⟩ := finish pin _ s f (initial pin f i)
  exact ⟨q,t,n,hp,hn,path_pack _ _ hp,output _ _ hg ht⟩


end Physical

end Holant.Channel.Filtration