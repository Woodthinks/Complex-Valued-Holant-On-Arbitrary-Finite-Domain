import Holant.ClassicalRouteObservations
import Holant.ClassicalRoutePhysicalMenu
import Holant.ClassicalCatalogRelabel
import Holant.ScalarBlock

/-! A single input choice on a physical wire reads the sector at either
incidence. The visit then observes the whole tuple at its actual vertex
in the register of `visitRows`. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed Conditional ClassicalSum Display Change
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {C D V σ J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection) (he : ∀ p, N.e p = Equiv.refl D)
  {L : σ → Type} [∀ u,Fintype (L u)] [Fintype J] [DecidableEq J]
  (K : Display.Catalog S L) (s : J → σ)
  (choice : ∀ t : N.Sources, Tuple L s → W.J t.val)

def routeEdgeCatalog {R : N.Sources → Type} [∀ t,Fintype (R t)]
    (name : ∀ t, R t ≃ W.J t.val) : Display.Catalog S R :=
  W.catalog.relabel Subtype.val name

def incidenceChoice (x : Tuple L s) : ∀ p, W.J p :=
  Equiv.piCongrLeft W.J N.sides (fun t => match t with
    | .inl p => choice p x
    | .inr p => (W.wireIndex he p.val).label (choice p x))

omit [DecidableEq D] [DecidableEq J] [∀ u,Fintype (L u)] [Fintype J] in
theorem incidenceChoice_left (x : Tuple L s) (p : N.Sources) :
    W.incidenceChoice he s choice x p.val = choice p x := by
  unfold incidenceChoice
  exact Equiv.piCongrLeft_apply_apply W.J N.sides _ (.inl p)

omit [DecidableEq D] [DecidableEq J] [∀ u,Fintype (L u)] [Fintype J] in
theorem incidenceChoice_right (x : Tuple L s) (p : N.Sources) :
    W.incidenceChoice he s choice x (N.σ p.val) = (W.wireIndex he p.val).label (choice p x) := by
  unfold incidenceChoice
  exact Equiv.piCongrLeft_apply_apply W.J N.sides _ (.inr p)

omit [DecidableEq D] in
theorem opposite_edge_projector (p : N.Sources) (a : W.J p.val) :
    (W.item (N.σ p.val)).E ((W.wireIndex he p.val).label a) =
      Conditional.mirror (N.e p.val) ((W.item p.val).E a) := by
  rw [W.wireIndex_source he p]
  have entry (F : N.Profile (N.σ p.val)) (h : F = (W.item p.val).reverse (t := p)) :
      F.E ((Profile.WireIndex.forwards h (he p.val)).label a) =
        Conditional.mirror (N.e p.val) ((W.item p.val).E a) := by
    subst F
    rfl
  exact entry _ (W.dual p)

variable (read : ∀ p : N.Sources, Display.Reads S (K.place s) (K.sectors s)
  (N.position p.val) (W.item p.val).E (choice p))

omit [DecidableEq D] in
include read in
theorem incidence_reads (p : Σ v,I v) :
    Display.Reads S (K.place s) (K.sectors s) (N.position p) (W.item p).E
      (fun x => W.incidenceChoice he s choice x p) := by
  obtain ⟨q,rfl⟩ := N.sides.surjective p
  cases q with
  | inl q =>
    change Display.Reads S (K.place s) (K.sectors s) (N.position q.val) (W.item q.val).E
      (fun x => W.incidenceChoice he s choice x q.val)
    rw [show (fun x => W.incidenceChoice he s choice x q.val) = choice q from
      funext (fun x => W.incidenceChoice_left he s choice x q)]
    exact read q
  | inr q =>
    change Display.Reads S (K.place s) (K.sectors s) (N.position (N.σ q.val)) (W.item (N.σ q.val)).E _
    have obs := (read q).mirror (N.dual q.val)
    change ((K.place s).pair (N.position (N.σ q.val))).Allows S
      (Register.control (K.sectors s) (fun x =>
        Conditional.mirror (N.e q.val) ((W.item q.val).E (choice q x)))) at obs
    simp only [← W.opposite_edge_projector he, ← W.incidenceChoice_right he s choice] at obs
    exact obs

include read in
theorem visit_rows_reads (H : Physical S) {f : LocalKet I (fun _ => D)} (hf : W.Flat f)
    (v : V) (i j : W.Positions v) (hij : i ≠ j) :
    let rows := W.visitRows H hf he v i j hij
    Display.Reads S (K.place s) (K.sectors s) rows.control rows.sectors
      (fun x a => W.incidenceChoice he s choice x ⟨v,a⟩) :=
  Display.Reads.tuple H (K.joint H s) W.catalog (fun i => ⟨v,i⟩) _
    (fun a => W.incidence_reads he K s choice read ⟨v,a⟩)

include read in
theorem route_anchor_reads [DecidableEq V] (H : Physical S) (p : W.Formal) :
    let rows := W.routeAnchor H p
    Display.Reads S (K.place s) (K.sectors s) rows.control rows.sectors
      (fun x => W.incidenceChoice he s choice x p.1) :=
  W.incidence_reads he K s choice read p.1

include read in
theorem route_visit_reads [DecidableEq V] (H : Physical S) {f : LocalKet I (fun _ => D)}
    (hf : W.Flat f) (v : V) (i j : W.Positions v) (hij : i ≠ j) :
    let rows := W.routeVisit H hf he v i j hij
    Display.Reads S (K.place s) (K.sectors s) rows.control rows.sectors
      (fun x a => W.incidenceChoice he s choice x ⟨v,a⟩) :=
  W.visit_rows_reads he K s choice read H hf v i j hij

end Holant.Pauli.Sites.Selection
