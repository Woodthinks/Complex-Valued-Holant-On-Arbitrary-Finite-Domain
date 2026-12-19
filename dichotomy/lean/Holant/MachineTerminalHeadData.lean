import Holant.MachineRouteTerminalRead

/-! Retain both the sector table and the individual matrix-slot tables
from the same terminal head search. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer.BasisMap
open Matrix Channel Descent
open scoped Classical

variable {D Y K Ω : Type} [Fintype D] [Fintype Y] [DecidableEq D] [DecidableEq Y]
  [Field K] [Field Ω]

theorem holds_sum {J : Type} [Fintype J] {π : Place Ω} {ρ : K →+* Ω}
    {a : BasisMap D Y Ω} {E : J → Channel.Op D} {P : J → Matrix Y Y K}
    (h : ∀ j,a.Holds π ρ (E j) (P j)) : a.Holds π ρ (∑ j,E j) (∑ j,P j) := by
  choose Q lift agrees using h
  refine ⟨∑ j,Q j,Along.sum lift,?_⟩
  rw [push_sum]
  ext i k
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun M : Matrix Y Y Ω => M i k) (agrees j)

theorem terminal_total {J I : Type} [Fintype J] [Fintype I]
    {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap D Y Ω}
    {E : J → Channel.Op D} {P : I → Matrix Y Y K} {W : Matrix Y Y K} {A : Channel.Op D}
    (tag : Cut.Used P ≃ J) (name : ∀ i : Cut.Used P,a.Holds π ρ (E (tag i)) (P i.val))
    (total : ∑ j,E j = A) (original : a.Holds π ρ A W) : ∑ i,P i = W := by
  have e : (∑ i : Cut.Used P, E (tag i)) = A := (tag.sum_comp E).trans total
  have p : (∑ i : Cut.Used P, P i.val) = ∑ i,P i := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro i missing
    by_contra nonzero
    exact missing ⟨⟨i,nonzero⟩,rfl⟩
  have projected := holds_sum name
  rw [e,p] at projected
  exact projected.unique original

end Holant.Oracle.Chart.Transfer.BasisMap

namespace Holant.Channel.Filtration.Data
open Matrix Oracle Oracle.Chart Oracle.Chart.Transfer Channel Descent Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (K x)] {e : Oracle.Index K}
  {d b : ℕ} {q : ∀ x, (S x).C × Bool → Page d D (S x).K}

omit [DecidableEq D] [∀ x,Field (K x)] [∀ x,Fintype (K x)] in
theorem InputData.read_head_matrix {A B : Type} (h : InputData enc S)
    {P : ∀ w : HeadRequest S, Matrix A B (K w.1)}
    (read : MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) P)
    {w : ∀ x, (S x).C} (wire : Book.Read enc (fun x => (S x).wires) w) :
    MatRead enc e (fun x => P ⟨x,w x⟩) := by
  have name : (wireIndex S).Item false (fun _ => True) enc w := Book.listed h.wires wire
  exact read.read (fun x => ⟨x,w x⟩) ((wireIndex S).call (a := id) (.identity _) name)

variable {Ω : HeadRequest S → Type} [∀ w, Field (Ω w)]
  [∀ w : HeadRequest S, Algebra (S w.1).K (K w.1)]
  [∀ w : HeadRequest S, Algebra (S w.1).K (Ω w)]
  {J : HeadRequest S → Type} [∀ w, Fintype (J w)]
  {p : HeadRequest S → ℕ} [∀ w, CharP (Ω w) (p w)]
  {π : ∀ w, Place (Ω w)} {a : ∀ w, BasisMap D D (Ω w)}
  {E : ∀ w, J w → Channel.Op D} {G : ∀ w, Slot.Grid (E w)}

/-- All the returned coordinates use the head's sector enumeration, so a
slot reader and a scalar-sector reader agree even when two blocks have the
same dimension. -/
theorem read_terminal_head_data
    (g : Extension.Indexed ((wireIndex S).inspect enc) ((order S).pull Sigma.fst) (e.pull Sigma.fst))
    (θ : ∀ w : HeadRequest S, K w.1 →ₐ[(S w.1).K] Ω w)
    (slot : ∀ w, (G w).I → Fin d) (size : ∀ w, Fintype.card (J w) ≤ b)
    (extension : ∀ w : HeadRequest S, b.factorial ∣ Module.finrank (S w.1).K (K w.1))
    (large : ∀ w, Fintype.card D < p w) (cut : ∀ w, Conditional.Sectors (E w))
    (terminal : Tape enc (Page.stateName (scanEnds S) (order S)) q)
    (copy : ∀ w : HeadRequest S, ((a w).pair (a w)).Holds (π w) (algebraMap (S w.1).K (Ω w))
      ((G w).gate ∅) (q w.1 (w.2,false)).copy)
    (cells : ∀ (w : HeadRequest S) i, ((a w).pair (a w)).Holds (π w) (algebraMap (S w.1).K (Ω w))
      ((G w).gate {i}) ((q w.1 (w.2,false)).cell (slot w i)))
    (lift : ∀ w j, ∃ M, Along (π w) (E w j) M)
    (hm : ∀ w (j : J w) (i : (G w).I), (Fintype.card (Slot.rest ((G w).T j) i) : Ω w) ≠ 0)
    (hn : ∀ w (j : J w) (i : (G w).I), (Fintype.card ((G w).T j i × (G w).T j i) : Ω w) ≠ 0) :
    ∃ (P : ∀ w : HeadRequest S, Fin b → Matrix D D (K w.1))
      (R : ∀ w : HeadRequest S, Fin b → Fin d → Matrix (D × D) (D × D) (K w.1))
      (tag : ∀ w : HeadRequest S, Cut.Used (P w) ≃ J w),
      (∀ j, MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun w => P w j)) ∧
      (∀ j i, MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun w => R w j i)) ∧
      (∀ w,Cut.Padded (P w)) ∧
      (∀ w (j : Cut.Used (P w)),(a w).Holds (π w) (θ w).toRingHom (E w (tag w j)) (P w j.val)) ∧
      ∀ w (j : Cut.Used (P w)) i,
        ((a w).pair (a w).dual).Holds (π w) (θ w).toRingHom
          ((G w).matrixSector i (tag w j)) (R w j.val (slot w i)) := by
  have covers (w : HeadRequest S) :
      ((a w).pair (a w)).Holds (π w) (algebraMap (S w.1).K (Ω w))
        (Cut.copy (E w)) (q w.1 (w.2,false)).copy := by
    simpa only [Slot.Grid.empty,Cut.copy,Register.control] using copy w
  let read := scan_head_page terminal
  obtain ⟨P,hP,padded⟩ := Page.sectors_from_copy g θ size extension large cut read covers lift
  have pad (w : HeadRequest S) := (padded w).1
  choose tag name using fun w => (padded w).2
  let T (w : HeadRequest S) (i : Fin d) := ((q w.1 (w.2,false)).cell i).map (algebraMap (S w.1).K (K w.1))
  have readCell (i : Fin d) : MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun w => T w i) :=
    fun j l => g.embed id _ (.identity _) (Page.read_cell read (k := fun _ => i) (.const _ i.val) j l)
  refine ⟨P,fun w j i => slotProjector (P w j) (T w i),tag,hP,
    fun j i => slotProjector_read g.field (hP j) (readCell i),pad,name,?_⟩
  intro w j i
  refine (G w).matrixSector_terminal i (tag w j) (cut w) (hm w _ i) (hn w _ i) (name w j) ?_
  obtain ⟨Z,hZ,eq⟩ := cells w i
  exact ⟨Z,hZ,(Matrix.ext fun j l => (θ w).commutes _).trans eq⟩

end Holant.Channel.Filtration.Data
