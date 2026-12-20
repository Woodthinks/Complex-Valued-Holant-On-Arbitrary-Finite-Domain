import Holant.ScalarCoverProbeValues

/-! Bounded local arity makes one pass of a portwise operator a
readable row. In particular the measured test uses two such passes. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {J : X → Type} [∀ x,Field (J x)] {e : Oracle.Index J} {v : ∀ x,(S x).W}

def ProbePorts (enc : X → Word) (e : Oracle.Index J) (S : X → Data D)
    (v : ∀ x,(S x).W) (R : ∀ x,(S x).I (v x) → Matrix D D (J x)) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,(S (r y)).I (v (r y))),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).pos (v (r y))) i →
    MatRead code (e.pull r) (fun y => R (r y) (i y))

variable {P R : ∀ x,(S x).I (v x) → Matrix D D (J x)}

theorem InputData.read_probe_apply (h : InputData enc S)
    (ops : e.RingOps false (fun _ => True) enc) (node : Read enc (fun x => (S x).nodes) v)
    (known : ProbePorts enc e S v R) {f : ∀ x,((S x).I (v x) → D) → J x}
    (row : ProbeValues enc e (fun x => (S x).localTable (v x)) f) :
    ProbeValues enc e (fun x => (S x).localTable (v x)) (fun x => kron (R x) *ᵥ f x) := by
  intro Y code r t hr ht
  refine (ops.read r hr).total ((h.labels_list node).read r hr) ?_
  intro Z word s u hs hu
  let src := r ∘ s
  have know := hr.read s hs
  let op := ops.read src know
  refine op.mul ?_ (row src u know hu)
  have ports := h.pos src (fun z => v (src z)) know (node.read src know)
  refine op.timesAll ports ?_
  intro W call a i ha hi
  have pos := ports.read a ha
  have val := Book.known (Book.lookup (i:=i) (P:=fun _ _ => D)
    (b:=fun _ _ => Book.fixed D) pos (ht.read (s ∘ a) (hs.read a ha)) hi)
  have key := Book.known (Book.lookup (i:=i) (P:=fun _ _ => D)
    (b:=fun _ _ => Book.fixed D) pos (hu.read a ha) hi)
  exact (known (src ∘ a) i (know.read a ha) hi).entry_at val key

theorem InputData.test_probes (h : InputData enc S) [∀ x,Algebra (S x).K (J x)]
    (extension : Extension.Indexed enc (order S) e)
    (node : Read enc (fun x => (S x).nodes) v)
    (left : ProbePorts enc e S v P) (right : ProbePorts enc e S v R) :
    Tests enc (fun x =>
      let z := kron (P x) *ᵥ (algebraMap (S x).K (J x) ∘ (S x).table (v x))
      ProbeRay z (kron (R x) *ᵥ z)) := by
  have val : ProbeValues enc e (fun x => (S x).localTable (v x))
      (fun x => algebraMap (S x).K (J x) ∘ (S x).table (v x)) := by
    intro Y word r t hr ht
    exact extension.embed r _ hr (h.entries r (fun y => v (r y)) t hr (node.read r hr) ht)
  let f := fun x => algebraMap (S x).K (J x) ∘ (S x).table (v x)
  let z := fun x => kron (P x) *ᵥ f x
  have first : ProbeValues enc e (fun x => (S x).localTable (v x)) z :=
    h.read_probe_apply extension.field node left (f:=f) @val
  exact probeValues_compare (u:=z) (v:=fun x => kron (R x) *ᵥ z x)
    extension.field (h.labels_list node) @first
    (h.read_probe_apply extension.field node right (f:=z) @first)

end Holant.Channel.Filtration.Data
