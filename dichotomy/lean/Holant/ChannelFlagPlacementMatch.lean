import Holant.ChannelFlagRotations
import Holant.EmpiricalGauge
import Holant.TorusRefined

/-! Simultaneous basis choices on all occupied edge blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection}

abbrev Slots (W : N.Selection) := ∀ s,(W.item s).Frames

variable {A : W.Diagonal r} (F : W.Slots)

def Reads (A : W.Diagonal r) (F : W.Slots) := ∀ s j,(A s).Admissible j (F s j)

variable (pin : (Σ s,I s) ≃ C × Bool)

abbrev headAt (pin : (Σ s,I s) ≃ C × Bool) (c : C) := pin.symm (c,false)

def physicalColumns (pin : (Σ s,I s) ≃ C × Bool) (r : N.Toral) (u : Many.Group C D)
    (s : Σ s,I s) :=
  matrixAtPort pin u s * N.codeMatrix s * (N.rotated r.Q s)ᴴ

structure Plan (pin : (Σ s,I s) ≃ C × Bool) (A : W.Diagonal r) (F : W.Slots) where
  u : Many.Group C D
  loc : ∀ c,(W.item (headAt pin c)).Index ↪ D
  preserves : Channel.Filtration.Physical.Respects (r.refined pin) u
  unitary : ∀ i,Triangular.dot (u i) = 1
  range : ∀ c,Set.range (loc c) = Set.range (N.code (headAt pin c))
  labels : ∀ c (x : (W.item (headAt pin c)).Index),
    r.refined pin c (loc c x) = r.a (headAt pin c) ((A (headAt pin c)).label x.1 x.2)
  shows : ∀ c,physicalColumns pin r u (headAt pin c) * Profile.basis (F (headAt pin c)) =
    inc ℂ (loc c)

theorem plan (h : Aligned N.sides pin) (H : Holant.Pauli.Physical S)
    (hf : Reads A F) : Nonempty (Plan pin A F) := by
  have he (c : C) (x : N.Kept (headAt pin c)) :
      r.refined pin c (N.code (headAt pin c) x) = r.a (headAt pin c) x := by
    have ht := r.refined_code h (headAt pin c) x
    simpa only [show pin (headAt pin c) = (c,false) from pin.apply_symm_apply _] using ht
  choose g a hg hi hr hl hu using fun c =>
    (A (headAt pin c)).matchAt H (F (headAt pin c)) (hf _) (r.refined pin c) (he c)
  refine ⟨⟨g,a,hg,hi,hr,hl,?_⟩⟩
  intro c
  have hm : matrixAtPort pin g (headAt pin c) = (g c).val := by
    rw [matrixAtPort,show pin (headAt pin c) = (c,false) from pin.apply_symm_apply _]
    rfl
  rw [physicalColumns,hm]
  exact hu c

end Holant.Pauli.Sites.Selection
