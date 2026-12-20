import Holant.MachineTerminalSectorRead

/-! Route menu enumeration varies the sector independently at each
input port. This also covers both ends of an input loop. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Book Oracle.Chart
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x,Field (L x)]
  [∀ x,Algebra (S x).K (L x)] {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W)
  (q : ∀ x,(S x).I (v x) → Fin b)
  (z : ∀ x,(S x).I (v x) → Fin (Fintype.card D))

def terminalPortSectorTable (x : X) : L x :=
  ∑ t : (S x).I (v x) → D,
    (∏ i,if dual (S x).pin (v x) i then
      F.paddedU ⟨x,edge (S x).pin (v x) i⟩ (q x i) (t i) (z x i)
    else F.paddedV ⟨x,edge (S x).pin (v x) i⟩ (q x i) (z x i) (t i)) *
      algebraMap (S x).K (L x) ((S x).table (v x) t)

theorem InputData.read_terminal_port_sector (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (sector : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) q)
    (letters : Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) z) :
    f.Val enc (terminalPortSectorTable F v q z) := by
  let ops := extension.field.read Sigma.fst (wireIndex S).origin
  refine extension.field.total (h.labels_list node) ?_
  intro Y code r t hr ht
  have ground := h.entries r (fun y => v (r y)) t hr (node.read r hr) ht
  refine (extension.field.read r hr).mul ?_ (extension.embed r _ hr ground)
  have ports := h.pos r (fun y => v (r y)) hr (node.read r hr)
  refine (extension.field.read r hr).timesAll ports ?_
  intro Z src a i ha hi
  let base := r ∘ a
  have origin : Computes src (fun y => enc (base y)) := hr.read a ha
  obtain ⟨wire,side⟩ := h.pin base (fun y => v (base y)) i origin (node.read base origin) hi
  let ask (y : Z) : HeadRequest S := ⟨base y,edge (S (base y)).pin (v (base y)) (i y)⟩
  have access : Computes src (fun y => (wireIndex S).inspect enc (ask y)) :=
    (wireIndex S).call origin (Book.listed (h.wires.read base origin) wire)
  have spin := Book.known (Book.lookup (i := i) (P := fun _ _ => D)
    (b := fun _ _ => Book.fixed D) (ports.read a ha) (ht.read a ha) hi)
  have digit := Book.known (Book.lookup (i := i) (P := fun _ _ => Fin (Fintype.card D))
    (b := fun _ _ => Book.fixed (Fin (Fintype.card D))) (ports.read a ha) (letters.read base origin) hi)
  have selected := Book.known (Book.lookup (i := i) (P := fun _ _ => Fin b)
    (b := fun _ _ => Book.fixed (Fin b)) (ports.read a ha) (sector.read base origin) hi)
  have out : (f.pull base).Val src (fun y =>
      if dual (S (base y)).pin (v (base y)) (i y) then
        F.paddedU (ask y) (q (base y) (i y)) (t (a y) (i y)) (z (base y) (i y))
      else F.paddedV (ask y) (q (base y) (i y)) (z (base y) (i y)) (t (a y) (i y))) := by
    apply (selected.branch (fun j y => Encoding.unary ((f.pull base).slot y
      (if dual (S (base y)).pin (v (base y)) (i y) then
        F.paddedU (ask y) j (t (a y) (i y)) (z (base y) (i y))
      else F.paddedV (ask y) j (z (base y) (i y)) (t (a y) (i y)))).val)
      (fun j => ?_))
    exact Oracle.Index.Item.choose (side.map (· = true))
      (((F.read_paddedU ops j).read ask access).entry_at spin digit)
      (((F.read_paddedV ops j).read ask access).entry_at digit spin)
  exact out

end Holant.Channel.Filtration.Data
