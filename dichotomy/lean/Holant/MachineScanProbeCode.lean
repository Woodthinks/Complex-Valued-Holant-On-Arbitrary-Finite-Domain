import Holant.MachineScanProposals
import Holant.MachineScanMaskCode

/-! The local registered-support scan and the purified cut search produce
machine proposals directly. These readers use only the numerical input
ket, active image projection, and matrices read from the page tape. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Matrix
open scoped Classical

variable {X J A R : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype R]
  {K P : X → Type} [∀ x, Field (K x)] {enc : X → Word} {e : Index K} {p : Index P}
  {u v : ∀ x, P x} {n : ℕ} {q : ∀ x, Page n A (K x)}
  (w : J ≃ A × R)
  {C T U : ∀ x, Matrix (J × J) (J × J) (K x)} {F : ∀ x, J → K x}
  {B : ∀ x, Matrix A A (K x)}
  (hq : Tape enc (name e) q) (hu : p.Item false (fun _ => True) enc u)
  (hv : p.Item false (fun _ => True) enc v)

include hq hu hv

theorem compile_cut (ops : e.RingOps false (fun _ => True) enc)
    (copy : MatRead enc e C) (slot : MatRead enc e T) (mask : MatRead enc e U)
    (ket : ∀ j, e.Item false (fun _ => True) enc (fun x => F x j))
    (active : MatRead enc e B)
    {M : ∀ x, Copy A (K x)} (observed : ∀ x, Observed n (Purify.array w (C x) (T x) (U x) (F x)) (B x) (M x))
    {k : X → Fin n} (hk : Counts enc (fun x => (k x).val)) :
    Tape enc (Proposal.name p e) (cutProposal q u v k M) :=
  write_cutProposal hq (Observed.read ops (Purify.program ops w copy slot mask ket) active observed) hu hv ops hk

variable {L Ω : X → Type} [∀ x, Field (L x)] [∀ x, Field (Ω x)]
  [∀ x, Fintype (K x)] [∀ x, Fintype (L x)]
  [∀ x, Algebra (K x) (L x)] [∀ x, Algebra (K x) (Ω x)] {l : Index L}

theorem compile_label (extension : Extension.Indexed enc e l) (θ : ∀ x, L x →ₐ[K x] Ω x)
    {m : ℕ} (degree : ∀ x, m.factorial ∣ Module.finrank (K x) (L x))
    (copy : MatRead enc e C) (ket : ∀ j, e.Item false (fun _ => True) enc (fun x => F x j))
    (active : MatRead enc e B) {M : ∀ x, Copy A (K x)}
    (labels : ∀ x, Nonempty (LabelData m w (Ω x) (C x) (F x) (B x) (M x))) :
    Tape enc (Proposal.name p e) (labelProposal q u v M) :=
  write_labelProposal hq (LabelData.read extension θ degree copy ket active labels) hu hv

end Holant.Oracle.Chart.Transfer.Page
