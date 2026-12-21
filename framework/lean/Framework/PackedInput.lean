import Framework.DecodedTable

/-! Realization of each original label, including the identity available in the incidence model. The ordinary diagram represents the same ordered tensor extended by zero to the word space. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D : Type} {m r : ℕ} (F : Alphabet D) (i : F.Label)
variable (s : Division m (F.degree i) r)

def source : Box F m where
  positions := Fin s.size
  lengths := s.len
  vertices := 1
  nodes := fun _ => i
  wiring := (Equiv.uniqueSigma (fun _ : Fin 1 => Fin (F.degree i))).trans s.port.symm

theorem source_size : (source F i s).arity ≤ r := by
  change Fintype.card (Fin s.size) ≤ r
  rw [Fintype.card_fin]
  exact s.width

variable [DecidableEq D]

theorem raw_source (x : Letters s.len → D) : (source F i s).raw x=F.table i (x ∘ s.port.symm) := by
  change (∏ v : Fin 1, F.table i (fun j => x ((source F i s).wiring ⟨v,j⟩)))=_
  rw [Fintype.prod_unique]
  rfl

variable [Fintype D] (K : Alphabet (Word D m)) (a : 0<m)

theorem input (h : Supplies F K)
    (g : ∃ G : Diagram K (Fin s.size), G.eval=(source F i s).value) :
    ∃ Y : Diagram K (Fin (F.degree i)),
      Y.eval=Bond.change F.table (States.inclusion (single D a)) i := by
  obtain ⟨G,u⟩ := g
  have k : G.eval=Function.extend (write s.len) (fun x => F.table i (x ∘ s.port.symm)) 0 := by
    rw [u,Box.value,funext (raw_source F i s)];rfl
  exact simulate a s.len (decoders F K a h) G s.port (F.table i) k

end Holant.Framework.Packing
