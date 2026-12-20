import Holant.MachineFibrePortEnds
import Holant.MachineFibrePhysicalAccess

/-! Locate an actual retained formal end in the compact fibre's local
register-port list. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)

def registerPosition (v : Fin (vertexCount (d := s))) (t : FormalEnd s a)
    (retained : G.retained t.1) (owner : s.formalOwner t = vertex v) : Fin (G.regArity v) :=
  (G.registerPorts (vertex v)).order ⟨t,retained,owner⟩

theorem registerPosition_tip (v : Fin (vertexCount (d := s))) (t : FormalEnd s a)
    (retained : G.retained t.1) (owner : s.formalOwner t = vertex v) :
    (G.regTip v (G.registerPosition v t retained owner)).val = t := by
  simp [regTip,registerPosition]

def pureEndAddress (t : FormalEnd s a) (pure : G.pure t.1) : End G.pureBook.entries.length :=
  (G.pureBook.order ⟨t.1,pure⟩,t.2)

def purePosition (t : FormalEnd s a) (pure : G.pure t.1) :=
  G.pureWiring.symm (G.pureEndAddress t pure)

theorem purePosition_end (t : FormalEnd s a) (pure : G.pure t.1) :
    G.pairEnd (G.purePosition t pure).1.1 (G.purePosition t pure).1.2
      (G.purePosition t pure).2 = t := by
  let q := G.purePosition t pure
  have eq := G.pureWiring.apply_symm_apply (G.pureEndAddress t pure)
  change G.pureAddress q.1.1 q.1.2 q.2 = G.pureEndAddress t pure at eq
  have wire := G.pureBook.order.injective (congrArg Prod.fst eq)
  have side := congrArg Prod.snd eq
  exact Prod.ext (congrArg Subtype.val wire) side

theorem purePosition_owner (t : FormalEnd s a) (pure : G.pure t.1) :
    vertex (G.purePosition t pure).1.1 = s.formalOwner t := by
  have site := G.pairEnd_site (G.purePosition t pure).1.1 (G.purePosition t pure).1.2
    (G.purePosition t pure).2
  rw [G.purePosition_end t pure] at site
  exact site.symm

variable {X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {H : ∀ x,PhysicalLayout (S x) a} (reads : Reads enc H)

include reads

theorem Reads.registerPosition_read {Y : Type} {code : Y → Word} (r : Y → X)
    (v : ∀ y,Fin (vertexCount (d := S (r y)))) (t : ∀ y,FormalEnd (S (r y)) a)
    (retained : ∀ y,(H (r y)).retained (t y).1)
    (owner : ∀ y,(S (r y)).formalOwner (t y) = vertex (v y))
    (hr : Computes code (fun y => enc (r y))) (hv : Counts code (fun y => (v y).val))
    (ht : Tape code (fun _ => endCode) t) :
    Counts code (fun y => ((H (r y)).registerPosition (v y) (t y) (retained y) (owner y)).val) := by
  have node := reads.vertexRead r hr hv
  have ports := reads.reg_at r hr node
  have tip : Read code (fun y => (H (r y)).registerPorts (vertex (v y)))
      (fun y => (⟨t y,retained y,owner y⟩ : (H (r y)).RegisterAt (vertex (v y)))) := ht
  exact Book.listed ports tip

theorem Reads.purePosition_read {Y : Type} {code : Y → Word} (r : Y → X)
    (t : ∀ y,FormalEnd (S (r y)) a) (pure : ∀ y,(H (r y)).pure (t y).1)
    (hr : Computes code (fun y => enc (r y))) (ht : Tape code (fun _ => endCode) t) :
    Counts code (fun y => ((H (r y)).purePosition (t y) (pure y)).1.1.val) ∧
    Counts code (fun y => ((H (r y)).purePosition (t y) (pure y)).1.2.val) ∧
    Tests code (fun y => ((H (r y)).purePosition (t y) (pure y)).2) := by
  have wire : Read code (fun y => (H (r y)).pureBook) (fun y => ⟨(t y).1,pure y⟩) := ht.fst
  have ordinal := Book.listed (reads.pures.read r hr) wire
  have address : Tape code (fun _ => endCode) (fun y => (H (r y)).pureEndAddress (t y) (pure y)) :=
    Tape.of_pair ordinal ht.snd
  exact reads.pureInverseRead r hr _ address

end Holant.Channel.Filtration.Data.PhysicalLayout
