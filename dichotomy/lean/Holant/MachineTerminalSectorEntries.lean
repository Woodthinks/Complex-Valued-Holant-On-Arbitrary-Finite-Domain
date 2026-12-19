import Holant.MachineTerminalHeadData
import Holant.PackedTerminalSectors
import Holant.ListedFiber

/-! Read the compressed local table by summing actual input entries in
the two paired frames. The input port bound bounds every row enumeration. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart

variable {X A B : Type} {enc : X → Word} {K : X → Type} {e : Oracle.Index K}
  {M : ∀ x, Matrix A B (K x)} {a : X → A} {b : X → B}

theorem MatRead.entry_at (read : MatRead enc e M) (row : Tests enc a) (column : Tests enc b) :
    e.Val enc (fun x => M x (a x) (b x)) :=
  (row.map₂ column Prod.mk).branch
    (fun ij x => Encoding.unary (e.slot x (M x ij.1 ij.2)).val)
    (fun ij => read ij.1 ij.2)

end Holant.Oracle.Chart

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix Physical
open scoped Classical

variable {X D A : Type} [Fintype D] [Nonempty D] [Fintype A] [Nonempty A]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x, Field (L x)]
  [∀ x, Algebra (S x).K (L x)] {f : Oracle.Index L}
  {U : ∀ w : HeadRequest S, Matrix D A (L w.1)} {V : ∀ w : HeadRequest S, Matrix A D (L w.1)}

/-- In numerical coordinates the return frame is transposed at the
opposite incidence. Both entries come from the same addressed wire. -/
theorem InputData.read_terminal_coefficient (h : InputData enc S) (g : Extension.Indexed enc (order S) f)
    (readU : MatRead ((wireIndex S).inspect enc) (f.pull Sigma.fst) U)
    (readV : MatRead ((wireIndex S).inspect enc) (f.pull Sigma.fst) V)
    {v : ∀ x,(S x).W} (node : Read enc (fun x => (S x).nodes) v)
    {z : ∀ x,(S x).I (v x) → A}
    (row : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed A)) z) :
    f.Val enc (fun x => compressActive (S x).pin (fun w => U ⟨x,w⟩) (fun w => V ⟨x,w⟩)
      (fun v t => algebraMap (S x).K (L x) ((S x).table v t)) (v x) (z x)) := by
  let value (x : X) := ∑ t : (S x).I (v x) → D,
    (∏ i : (S x).I (v x), if dual (S x).pin (v x) i then
      U ⟨x,edge (S x).pin (v x) i⟩ (t i) (z x i)
      else V ⟨x,edge (S x).pin (v x) i⟩ (z x i) (t i)) *
      algebraMap (S x).K (L x) ((S x).table (v x) t)
  have result : f.Val enc value := by
    refine g.field.total (h.labels_list node) ?_
    intro Y code r t hr ht
    have ground := h.entries r (fun y => v (r y)) t hr (node.read r hr) ht
    refine (g.field.read r hr).mul ?_ (g.embed r _ hr ground)
    have ports := h.pos r (fun y => v (r y)) hr (node.read r hr)
    refine (g.field.read r hr).timesAll ports ?_
    intro Z src s i hs hi
    let base := r ∘ s
    have know : Computes src (fun u => enc (base u)) := hr.read s hs
    obtain ⟨wire,side⟩ := h.pin base (fun u => v (base u)) i know (node.read base know) hi
    let ask (u : Z) : HeadRequest S := ⟨base u,edge (S (base u)).pin (v (base u)) (i u)⟩
    have named : Computes src (fun u => (wireIndex S).inspect enc (ask u)) :=
      (wireIndex S).call know (Book.listed (h.wires.read base know) wire)
    have spin := Book.known (Book.lookup (i := i) (P := fun _ _ => D) (b := fun _ _ => Book.fixed D) (ports.read s hs) (ht.read s hs) hi)
    have digit := Book.known (Book.lookup (i := i) (P := fun _ _ => A) (b := fun _ _ => Book.fixed A) (ports.read s hs) (row.read base know) hi)
    exact Index.Item.choose (side.map (· = true)) ((readU.read ask named).entry_at spin digit)
      ((readV.read ask named).entry_at digit spin)
  refine result.cong fun x => ?_
  unfold value compressActive
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (· * algebraMap (S x).K (L x) ((S x).table (v x) t))
  apply Finset.prod_congr rfl
  intro i _
  by_cases side : dual (S x).pin (v x) i = true
  · simp only [incidenceWrite,ite_eq_left side,Matrix.transpose_apply]
  · simp only [incidenceWrite,ite_eq_right side]

end Holant.Channel.Filtration.Data
