import Holant.MachineRouteIncidences
import Holant.MachineTerminalPaired
import Holant.MachineScanBootstrap

/-! Formal route ends address the same head projector table at both
orientations. The head programmer is run with the wire address alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Data
open Matrix Oracle Oracle.Chart Oracle.Chart.Transfer Oracle.Tour

variable {X D Y : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K} {b d : ℕ}

def formalSlotProjector (R : ∀ x, (S x).C → Fin b → Fin d → Matrix Y Y (K x))
    (x : X) (s : End ((S x).formalSize d)) (j : Fin b) : Matrix Y Y (K x) :=
  oriented s.2 (R x ((S x).formalWire s) j ((S x).formalSlot s))

omit [Fintype D] in
theorem formalSlotProjector_flip (R : ∀ x, (S x).C → Fin b → Fin d → Matrix Y Y (K x))
    (x : X) (s : End ((S x).formalSize d)) (j : Fin b) :
    formalSlotProjector R x (formalFlip s) j = (formalSlotProjector R x s j)ᵀ :=
  oriented_flip _ _

theorem InputData.formal_slot_projector [NeZero b] [NeZero d] (h : InputData enc S)
    {R : ∀ x, (S x).C → Fin b → Fin d → Matrix Y Y (K x)}
    (read : ∀ j i, MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst)
      (fun s => R s.1 s.2 j i))
    {s : ∀ x, End ((S x).formalSize d)} {j : X → Fin b}
    (hs : Tape enc (fun _ => endCode) s) (hj : Counts enc (fun x => (j x).val)) :
    MatRead enc e (fun x => formalSlotProjector R x (s x) (j x)) := by
  let w (x : X) := (S x).formalWire (s x)
  let r : X → Σ x, (S x).C := fun x => ⟨x,w x⟩
  have hw : (wireIndex S).Item false (fun _ => True) enc w := by
    apply (hs.fst.finite.div (.const _ d)).cong
    intro x
    change (s x).1.val / d = ((S x).wires.order ((S x).wires.order.symm
      (finProdFinEquiv.symm (s x).1).1)).val
    rw [Equiv.apply_symm_apply]
    rfl
  have hr : Computes enc (fun x => (wireIndex S).inspect enc (r x)) :=
    (wireIndex S).call (a := id) (.identity _) hw
  exact read_oriented_slot (fun j i => (read j i).read r hr) hs.snd.bool hj (h.formal_end hs).2

section Search
open Channel Descent Pauli
abbrev HeadRequest (S : X → Data D) := Σ x, (S x).C
variable [DecidableEq D] [NeZero b] [NeZero d]
  {L : HeadRequest S → Type} [∀ w, Field (L w)]
  [∀ x, Fintype (K x)] [∀ w : HeadRequest S, Algebra (S w.1).K (K w.1)]
  [∀ w : HeadRequest S, Algebra (S w.1).K (L w)]
  {J : HeadRequest S → Type} [∀ w, Fintype (J w)]
  {p : HeadRequest S → ℕ} [∀ w, CharP (L w) (p w)]
  {π : ∀ w, Place (L w)} {a : ∀ w, BasisMap D D (L w)}
  {q : ∀ x, (S x).C × Bool → Page d D (S x).K}
  {E : ∀ w, J w → Channel.Op D} {G : ∀ w, Slot.Grid (E w)}

/-- Search once per head from the terminal state. The output reads every
formal end by reusing that wire's computed label and slot arrays. -/
theorem InputData.read_terminal_projectors (h : InputData enc S)
    (g : Extension.Indexed ((wireIndex S).inspect enc) ((order S).pull Sigma.fst) (e.pull Sigma.fst))
    (θ : ∀ w : HeadRequest S, K w.1 →ₐ[(S w.1).K] L w)
    (slot : ∀ w, (G w).I → Fin d)
    (places : ∀ w, Fintype.card (J w) ≤ b)
    (extension : ∀ w : HeadRequest S, b.factorial ∣ Module.finrank (S w.1).K (K w.1))
    (hchar : ∀ w, Fintype.card D < p w) (hE : ∀ w, Conditional.Sectors (E w))
    (terminal : Tape enc (Page.stateName (scanEnds S) (order S)) q)
    (copy : ∀ w : HeadRequest S, ((a w).pair (a w)).Holds (π w) (algebraMap (S w.1).K (L w))
      ((G w).gate ∅) (q w.1 (w.2,false)).copy)
    (cells : ∀ (w : HeadRequest S) i, ((a w).pair (a w)).Holds (π w) (algebraMap (S w.1).K (L w))
      ((G w).gate {i}) ((q w.1 (w.2,false)).cell (slot w i)))
    (lifts : ∀ w j, ∃ R, Along (π w) (E w j) R)
    (hm : ∀ w (j : J w) (i : (G w).I), (Fintype.card (Slot.rest ((G w).T j) i) : L w) ≠ 0)
    (hn : ∀ w (j : J w) (i : (G w).I), (Fintype.card ((G w).T j i × (G w).T j i) : L w) ≠ 0) :
    ∃ (P : ∀ w : HeadRequest S, Fin b → Matrix D D (K w.1))
      (R : ∀ x, (S x).C → Fin b → Fin d → Matrix (D × D) (D × D) (K x)),
      (∀ (s : ∀ x, End ((S x).formalSize d)) (j : X → Fin b),
        Tape enc (fun _ => endCode) s → Counts enc (fun x => (j x).val) →
        MatRead enc e (fun x => formalSlotProjector R x (s x) (j x))) ∧
      ∀ w : HeadRequest S, ∃ tag : Cut.Used (P w) ≃ J w, ∀ (j : Cut.Used (P w)) i,
        ((a w).pair (a w).dual).Holds (π w) (θ w).toRingHom
          ((G w).matrixSector i (tag j)) (R w.1 w.2 j.val (slot w i)) := by
  obtain ⟨P,R,_,readR,names⟩ := Page.read_named_projectors g θ slot places extension hchar hE
    (scan_head_page terminal) copy cells lifts hm hn
  refine ⟨P,fun x c j i => R ⟨x,c⟩ j i,?_,names⟩
  exact fun _ _ hs hj => h.formal_slot_projector readR hs hj

end Search
end Holant.Channel.Filtration.Data
