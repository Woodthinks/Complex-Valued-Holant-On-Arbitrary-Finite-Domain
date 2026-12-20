import Holant.ResidueTerminalVisitQuery
import Holant.ResidueTerminalPointQuery

/-! The reversed exit of an active local visit is a present physical
point, including the other incidence of a self-loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Oracle.Tour Physical
open scoped Classical

variable {D : Type} [Fintype D] {a b : ℕ} [NeZero b]

omit [Fintype D] in
theorem visitPort_edge (s : Data D) (u : FormalEnd s a) :
    edge s.pin (s.visitOwner u) (s.visitPort u) = s.formalWire u := by
  unfold visitPort visitOwner formalIncidence Physical.edge
  exact congrArg Prod.fst (s.pin.apply_symm_apply (s.formalWire u,u.2))
omit [Fintype D] in
theorem visitExit_edge (s : Data D) (u v : FormalEnd s a)
    (same : s.visitOwner (formalFlip v) = s.visitOwner u) :
    edge s.pin (s.visitOwner u) (s.visitExit u v same) = s.formalWire v := by
  have move {w w' : s.W} (h : w = w') (i : s.I w) :
      edge s.pin w' (h ▸ i) = edge s.pin w i := by
    subst w'
    rfl
  exact (move same (s.visitPort (formalFlip v))).trans (s.visitPort_edge (formalFlip v))

omit [Fintype D] [NeZero b] in
theorem routeProjector_flip {X Y : Type} {S : X → Data D} {K : X → Type} [∀ x,Field (K x)]
    (R : ∀ x,(S x).C → Fin b → Fin a → Matrix Y Y (K x))
    {r : ℕ} (index : Fin r ≃ Y) (x : X) (s : End ((S x).formalSize a)) (j : Fin b) :
    routeProjector R index x (formalFlip s) j = (routeProjector R index x s j)ᵀ := by
  unfold routeProjector
  rw [formalSlotProjector_flip]
  rfl

end Holant.Channel.Filtration.Data

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

omit [(x : X) → Fintype (J x)] in
theorem visit_exit_point_present (q : Q) (active : heads.visitActive q)
    (sectors : heads.visitPortSectorsLive q) :
    heads.pointPresent q.origin (formalFlip q.finish,visitTarget q) := by
  have same : (S q.origin).visitOwner (formalFlip q.finish) = (S q.origin).visitOwner q.start :=
    active.1.1.symm
  let port := (S q.origin).visitExit q.start q.finish same
  have label : visitTarget q = q.labels port := by
    simp [visitTarget,visitExitLabel,same,port]
  have wire := (S q.origin).visitExit_edge q.start q.finish same
  constructor
  · change heads.P ⟨q.origin,(S q.origin).formalWire (formalFlip q.finish)⟩ (visitTarget q) ≠ 0
    rw [label]
    change heads.P ⟨q.origin,(S q.origin).formalWire q.finish⟩ (q.labels port) ≠ 0
    rw [← wire]
    exact sectors port
  · intro dead
    have transposed : (Data.routeProjector heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D)
        q.origin q.finish (visitTarget q))ᵀ = 0 := by
      simpa only [pointProjector,Data.routeProjector_flip] using dead
    exact active.2.2 (Matrix.transpose_injective (transposed.trans Matrix.transpose_zero.symm))

end Holant.Oracle.Modular.TerminalProjectors
