import Holant.MachineRelayPhysical
import Holant.MachineFuseLeast

/-!
# Propagation witnesses in the incidence graph

Every pure pair used as a step transports the entire set of
projective lines, independently of the local branch from which
the two endpoint packets were first obtained.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Chart
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}
  (F : W.Registering) {f : ∀ v, Config (Local I B v) → ℂ}

abbrev SpaceAt (x : W.Point) := (W.item x.1).L.T x.2.1 x.2.2
abbrev packet (x : W.Point) (hx : W.witnessed x) :=
  F x.1 x.2.1 x.2.2 hx

def Lines (x : W.Point) (P : Op (SpaceAt x × SpaceAt x)) : Prop :=
  ∃ (hx : W.witnessed x) (j : Fin (packet F x hx).n), P = (packet F x hx).T.lineProjector j

theorem local_lines (v : V) (a : W.LabelsAt v) (i : W.keep v a)
    (P : Op (W.Row v a i.val × W.Row v a i.val)) :
    Lines F (W.point v a i.val) P ↔ ∃ j, P = (here F v a i).T.lineProjector j :=
  ⟨fun ⟨_,e⟩ => e,fun e => ⟨(W.keep_iff v a i.val).mp i.property,e⟩⟩

variable [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)
  (avail : ∀ v, Available (N.P v) S (f v)) (v : V) (a : W.LabelsAt v)
  {c : ℂ} {i j : W.Positions v} (hr : Ready (c • W.ketAt f v a))

include H avail hr in
theorem pair_lines (b : hr.Bond i j) (Q : Paired (c • W.ketAt f v a) i j)
    (hx : W.witnessed (W.point v a i)) :
    ∃ Z : Matrix (W.Row v a j) (W.Row v a i) ℂ, Q.W * Z = 1 ∧ Z * Q.W = 1 ∧
      ∀ P, Lines F (W.point v a j) P ↔
        ∃ M, Lines F (W.point v a i) M ∧ P = Relay.pass Q.W Z M := by
  let x : W.keep v a := ⟨i,(W.keep_iff v a i).mpr hx⟩
  let y : W.keep v a := ⟨j,W.along v a H (avail v) hr b x.property⟩
  obtain ⟨h,hg⟩ := project F v a H x
  obtain ⟨w,hd⟩ := project F v a H y
  have he := History.selected H (Slot.Array.grid (W.grids v)) a
    (family_sectors (fun t => (W.item ⟨v,t⟩).panel.sectors)) (W.history H v a).has j
    (Slot.Array.available (W.grids v) H (fun i => (W.item ⟨v,i⟩).gates) _)
  let _ := (here F v a x).group
  let _ := (here F v a y).group
  obtain ⟨Z,hz,hw,e,hp⟩ := History.transition H ((Slot.Array.grid (W.grids v)).iso a)
    hr (W.ketAt_available H v a (avail v) c) (here F v a x).T (here F v a y).T Q he hg hd
  refine ⟨Z,hz,hw,?_⟩
  intro P
  constructor
  · intro g
    obtain ⟨k,hk⟩ := (local_lines F v a y P).mp g
    exact ⟨_,(local_lines F v a x _).mpr ⟨e k,rfl⟩,hk.trans (hp k)⟩
  rintro ⟨M,hm,rfl⟩
  obtain ⟨k,rfl⟩ := (local_lines F v a x M).mp hm
  exact (local_lines F v a y _).mpr ⟨e.symm k,by
    have hu := hp (e.symm k)
    rw [e.apply_symm_apply] at hu
    exact hu.symm⟩

end Holant.Pauli.Sites.Selection
