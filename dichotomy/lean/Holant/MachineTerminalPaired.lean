import Holant.MachineTerminalSectors
import Holant.ClassicalRouteWire

/-! A physical wire has one numerical sector enumeration. The second
endpoint reuses the same sector and slot addresses and transposes the
matrices read at the first endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Oracle.Chart
open Matrix

variable {I Y K : Type}

def oriented [Zero K] (b : Bool) (M : Matrix Y Y K) : Matrix Y Y K :=
  if b then Mᵀ else M

@[simp] theorem oriented_false [Zero K] (M : Matrix Y Y K) : oriented false M = M := rfl
@[simp] theorem oriented_true [Zero K] (M : Matrix Y Y K) : oriented true M = Mᵀ := rfl

theorem oriented_flip [Zero K] (b : Bool) (M : Matrix Y Y K) :
    oriented (!b) M = (oriented b M)ᵀ := by
  cases b <;> simp [oriented]

def Cut.Used.transpose [Field K] (P : I → Matrix Y Y K) :
    Cut.Used (fun i => (P i)ᵀ) ≃ Cut.Used P where
  toFun i := ⟨i.val,fun e => i.property ((congrArg Matrix.transpose e).trans Matrix.transpose_zero)⟩
  invFun i := ⟨i.val,fun e => i.property (Matrix.transpose_injective (e.trans Matrix.transpose_zero.symm))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Cut.Padded.transpose [Fintype Y] [Field K] {P : I → Matrix Y Y K} (h : Cut.Padded P) :
    Cut.Padded (fun i => (P i)ᵀ) where
  idem i := by rw [← Matrix.transpose_mul,h.idem]
  orth i j ne := by rw [← Matrix.transpose_mul,h.orth j i ne.symm,Matrix.transpose_zero]

section Read
variable {X : Type} {enc : X → Word} {L : X → Type} {e : Index L}
  [∀ x, Field (L x)] {a : ℕ} {b n : ℕ}
  {M : ∀ x, Fin b → Fin n → Matrix Y Y (L x)}

theorem read_oriented_address (hM : ∀ j i, MatRead enc e (fun x => M x j i))
    {side : X → Bool} {j : X → Fin b} {i : X → Fin n}
    (hs : Tests enc side) (hj : Tests enc j) (hi : Tests enc i) :
    MatRead enc e (fun x => oriented (side x) (M x (j x) (i x))) := by
  intro s t
  have h := hs.map₂ (hj.map₂ hi Prod.mk) Prod.mk
  refine h.branch
    (fun z x => Encoding.unary (e.slot x (oriented z.1 (M x z.2.1 z.2.2) s t)).val) ?_
  rintro ⟨_ | _,j,i⟩
  · exact hM j i s t
  · exact hM j i t s

theorem read_oriented_slot (hM : ∀ j i, MatRead enc e (fun x => M x j i))
    [NeZero b] [NeZero n] {side : X → Bool} {j : X → Fin b} {i : X → Fin n}
    (hs : Tests enc side) (hj : Counts enc (fun x => (j x).val))
    (hi : Counts enc (fun x => (i x).val)) :
    MatRead enc e (fun x => oriented (side x) (M x (j x) (i x))) :=
  read_oriented_address hM hs hj.asFin hi.asFin

end Read
end Holant.Oracle.Chart

namespace Holant.Oracle.Chart.Transfer.BasisMap

variable {X Y W Z K : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq Z] [Field K]

theorem dual_product (a : BasisMap X Y K) (b : BasisMap W Z K) :
    (a.pair b).dual = a.dual.pair b.dual := by
  cases a
  cases b
  rfl

end Holant.Oracle.Chart.Transfer.BasisMap

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer Descent

variable {C D V Y K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [Fintype V]
  [DecidableEq D] [Fintype Y] [DecidableEq Y] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {t : N.Sources}
  {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap D Y Ω}

theorem sector_reverse_holds (L : N.Profile t.val) (j : L.J)
    (wire : N.e t.val = Equiv.refl D) {P : Matrix Y Y K}
    (h : a.Holds π ρ (L.E j) P) :
    a.dual.Holds π ρ ((L.reverse (t := t)).E j) Pᵀ := by
  change a.dual.Holds π ρ (Conditional.mirror (N.e t.val) (L.E j)) Pᵀ
  rw [wire]
  exact h.transpose

theorem matrixSector_reverse_holds (L : N.Profile t.val) (p : L.Point)
    (wire : N.e t.val = Equiv.refl D) {T : Matrix (Y × Y) (Y × Y) K}
    (h : (a.pair a.dual).Holds π ρ (L.L.matrixSector p.2 p.1) T) :
    ((a.pair a.dual).dual).Holds π ρ ((L.reverse (t := t)).L.matrixSector p.2 p.1) Tᵀ := by
  have e := L.reverse_matrixSector p
  rw [wire] at e
  have eq : (L.reverse (t := t)).L.matrixSector p.2 p.1 = (L.L.matrixSector p.2 p.1)ᵀ := e
  rw [eq]
  exact h.transpose

end Holant.Pauli.Sites.Profile

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Chart.Transfer

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {n : ℕ}
  {q : ∀ x, (S x).C × Bool → Page n D (S x).K}

/-- A single terminal state lookup on the physical head is the input
of the named projector search for that wire. -/
theorem scan_head_page (h : Tape enc (Page.stateName (scanEnds S) (order S)) q) :
    Tape ((wireIndex S).inspect enc) (Page.name ((order S).pull Sigma.fst))
      (fun s => q s.1 (s.2,false)) := by
  let a := wireIndex S
  let r : (Σ x, (S x).C) → X := Sigma.fst
  have src : Computes (a.inspect enc) (fun s => enc (r s)) := a.origin
  have clock : ((Index.fixed X Bool).pull r).Clock false (fun _ => True) (a.inspect enc) :=
    .const _ _
  have head : (((wireIndex S).pull r).pair ((Index.fixed X Bool).pull r)).Item false (fun _ => True)
      (a.inspect enc) (fun s => (s.2,false)) :=
    (Index.pair_item clock _).mpr ⟨a.element,.const _ (Fintype.equivFin Bool false).val⟩
  exact Page.state_entry (p := (scanEnds S).pull r) (e := (order S).pull r)
    (h.read r src) head

end Holant.Channel.Filtration.Data
