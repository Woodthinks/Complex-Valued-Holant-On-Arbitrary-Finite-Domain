import Holant.ResidueTerminalRouteProduction
import Holant.ClassicalRouteRegroupedPanel

/-! Bound every production prefix by its matched physical route. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Cook.Directed Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Routing Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "box" => Fintype.card (D × D)
local notation "ends" => (fun x => End ((S x).formalSize d))
local notation "vertex" => (fun x (s : ends x) => ((S x).formalIncidence s).1)

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (visit : ∀ x (s _t : (fun x => End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))) x), (((terminalData T G ρ e i₀ z) x).I ((fun x (s : (fun x => End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))) x) => (((terminalData T G ρ e i₀ z) x).formalIncidence s).1) x s) → Fin (Fintype.card D)) →
    Option (Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J x)))
  {guide : ∀ x,Guide (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) (Fintype.card D)}
  {α : Type} [Fintype α] [DecidableEq α] {B : Bundle α} {gates : Set (Gate B D)}
  (H : Pauli.Physical gates) {O : X → Type} [∀ x,CommRing (O x)]
  (φ : ∀ x,O x →+* ℂ) (residue : ∀ x,O x →+* J x)
  (choice : X → Type)

include H in
omit [(x : X) → Fintype (J x)] in
theorem routeSite_limited_of_physical
    (capacity : d*d*box^4 ≤ w)
    (physical : ∀ x (p : Oracle.Tour.Path ((S x).formalSize d)), p.Proper → (guide x).Permits p →
      ∃ (C : Oracle.Transfer.Visits (choice x) d box ℂ p.steps)
        (P : Pauli.Route.Passage gates (φ x) (residue x) C ((heads.routeSite bound visit x).data p)), P.Local) :
    ∀ x,(heads.routeSite bound visit x).Limited (guide x) w := by
  intro x p proper permits i
  have h := Pauli.Route.limited_of_physical_routes (heads.routeSite bound visit x) (guide x) H (physical x)
  exact (h p proper permits i).trans capacity

end Holant.Oracle.Modular.TerminalProjectors
