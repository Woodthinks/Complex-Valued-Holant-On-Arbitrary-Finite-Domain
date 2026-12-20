import Holant.ScalarCoverNativeReducedFactor


set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

/-- Move the native slot units into the two ends of each omitted pair.
The units on retained positions are one and therefore leave the register intact. -/
private theorem absorb_native_weights {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
    {g : Config D → ℂ} {h : Ready g} {s : Finset I} (ret : h.Retained s)
    {native whole reg : Config D → K} {pair : Config D → h.LeftOut s → K}
    (units : ∃ (c : Kˣ) (H : ∀ i,D i → Kˣ),
      (∀ z : Config D,native z = ((c : K) * ∏ i,(H i (z i) : K)) * whole z) ∧
      ∀ i ∈ s,∀ y,H i y = 1)
    (factor : ∀ z,whole z = reg z * ∏ p,pair z p) :
    ∃ (c : Kˣ) (first : ∀ p : h.LeftOut s,D p.val.val.1 → Kˣ)
      (last : ∀ p : h.LeftOut s,D p.val.val.2 → Kˣ),
      ∀ z : Config D,native z = (c : K) *
        (reg z * ∏ p : h.LeftOut s,(last p (z p.val.val.2) : K) *
          pair z p * (first p (z p.val.val.1) : K)) := by
  obtain ⟨c,H,read,one⟩ := units
  refine ⟨c,fun p => H p.val.val.1,fun p => H p.val.val.2,?_⟩
  intro z
  rw [read,factor,ret.product_left_out H z one]
  simp only [Finset.prod_mul_distrib]
  ring

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}

variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

variable (edge : Fin G.edges → Equiv.Perm Unit)
  (x : Unit → ∀ v, Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (h : ∀ q e, ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e true
    (x (edge e q) (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e true)) =
      ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e false (x q (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e false)))
  (T : ∀ u, CoverBlock (A:=n.scan.diagonal) (F:=n.placement.slots) x u)
  (rows : IntegralRows n.place book.table x T)

/-- Factor a native row into the reduced register and its pure matrices.
The two functions returned for each pair multiply its first and last entries. -/
abbrev native_rows_at (u : Unit × Fin G.vertices) :=
  absorb_native_weights ((W).compatibleSet f u.2 (x u.1 u.2).val (T u).ready)
    (book.native_slot_factors_reduce u.2 (x u.1 u.2))
    (book.native_reduced_factor x T rows u)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
