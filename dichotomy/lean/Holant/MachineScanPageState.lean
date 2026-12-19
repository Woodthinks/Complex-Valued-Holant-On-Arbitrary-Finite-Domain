import Holant.MachineScanPageCode
import Holant.MachineElement
import Holant.MachineRetain

/-! The mutable numerical state of a scan consists of one page at every
numbered incidence. One transition replaces a chosen page and the
transpose page at its opposite end. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Matrix Encoding
open scoped Classical

variable {X Y E : Type} {K J : X → Type} [Fintype E]
  {enc : X → Word} {code : Y → Word} {e : Index K} {p : Index J} {d : ℕ}

def stateName (p : Index J) (e : Index K) (x : X) (q : J x → Page d E (K x)) : Word :=
  p.table x (fun i => name e x (q i))

theorem state_bound (p : Index J) (e : Index K) (x : X) (q : J x → Page d E (K x))
    (h : ∀ i, (q i).count ≤ d) :
    (stateName p e x q).length ≤ p.length x * (2*space E d (e.length x)+1) :=
  Oracle.vector_size _ (fun i => name_bound e x _ (h ((p.slot x).symm i)))

theorem state_entry {q : ∀ x, J x → Page d E (K x)} (h : Tape enc (stateName p e) q)
    {i : ∀ x, J x} (hi : p.Item false (fun _ => True) enc i) : Tape enc (name e) (fun x => q x (i x)) :=
  p.lookup h hi

theorem state_encode {q : ∀ x, J x → Page d E (K x)} (hp : p.Clock false (fun _ => True) enc)
    (read : Tape (p.inspect enc) (name (e.pull Sigma.fst)) (fun s => q s.1 s.2)) :
    Tape enc (stateName p e) q :=
  p.tabulate hp read

section Update

variable [∀ x, Field (K x)] {q : ∀ x, J x → Page d E (K x)} {x : X}

/-- Replace the two ends of one physical edge in a single transition. -/
def replace (q : J x → Page d E (K x)) (u v : J x) (c : Page d E (K x)) (i : J x) :
    Page d E (K x) := if i = u then c else if i = v then c.dual else q i

omit [∀ x, Field (K x)] in
theorem state_replace (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    {u v : ∀ x, J x} (hu : p.Item false (fun _ => True) enc u) (hv : p.Item false (fun _ => True) enc v)
    {c : ∀ x, Page d E (K x)} (hc : Tape enc (name e) c) :
    Tape enc (stateName p e) (fun x => replace (q x) (u x) (v x) (c x)) := by
  apply state_encode hp
  let r : (x : X) × J x → X := Sigma.fst
  have origin : Computes (p.inspect enc) (fun s => enc (r s)) := p.origin
  have i : (p.pull r).Item false (fun _ => True) (p.inspect enc) (fun s => s.2) := p.element
  have next := hc.read r origin
  exact Tape.choose (i.eq (hu.read r origin)) next
    (Tape.choose (i.eq (hv.read r origin)) (write_dual next)
      (state_entry (p := p.pull r) (e := e.pull r) (h.read r origin) i))

omit [∀ x, Field (K x)] in
theorem state_reset (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    {u v : ∀ x, J x} (hu : p.Item false (fun _ => True) enc u) (hv : p.Item false (fun _ => True) enc v)
    {M : ∀ x, Copy E (K x)} (m : MatRead enc e M) :
    Tape enc (stateName p e) (fun x => replace (q x) (u x) (v x) (whole (M x))) :=
  state_replace h hp hu hv (write_whole m)

theorem state_split (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    (ops : e.RingOps false (fun _ => True) enc)
    {u v : ∀ x, J x} (hu : p.Item false (fun _ => True) enc u) (hv : p.Item false (fun _ => True) enc v)
    {k : X → Fin d} (hk : Counts enc (fun x => (k x).val))
    {M : ∀ x, Copy E (K x)} (m : MatRead enc e M) :
    Tape enc (stateName p e) (fun x => replace (q x) (u x) (v x) ((q x (u x)).split (k x) (M x))) :=
  state_replace h hp hu hv (write_split (state_entry h hu) ops hk m)

end Update
end Holant.Oracle.Chart.Transfer.Page
