import Holant.ResidueTerminalPointEncoding
import Holant.ResidueTerminalPointBond
import Holant.ResidueTerminalPhysicalBond

/-! Transport the compiled padded-point reachability back to the exact
physical selection points of the same terminal book. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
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
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "W" => (fun x => (model x).model.scan.Selection)

omit [(x : X) → Fintype (J x)] in
theorem physical_reachable_read (live bond : Q → Prop) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond)
    (physicalSeed : ∀ x,(W x).Point → Prop)
    (physicalStep : ∀ x,(W x).Point → (W x).Point → Prop)
    (start : ∀ x u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔ physicalSeed x u)
    (edge : ∀ x u v,heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      physicalStep x u v)
    (p : ∀ x,(W x).Point)
    (pointRead : (Data.terminalPointIndex («S» := S) (a := d) (b := d)).Item false (fun _ => True) enc
      (fun x => heads.encodePoint x (p x))) :
    Tests enc (fun x => Oracle.Propagation.closure (physicalSeed x) (physicalStep x) (p x)) := by
  have machine := heads.point_reachable_read live bond data ops arity liveRead bondRead
    (fun x => heads.encodePoint x (p x)) pointRead
  exact machine.iff fun x => heads.point_closure_numbered x (heads.pointFreeSeed live bond x)
    (heads.pointStep live bond x) (physicalSeed x) (physicalStep x) (start x) (edge x)
    (fun _ h => heads.point_seed_present live bond h)
    (fun _ _ h => heads.point_step_present_right live bond h) (p x)

omit [(x : X) → Fintype (J x)] in
theorem choiceHit_iff_reachable (live bond : Q → Prop) (x : X)
    (choice : (S x).C → Fin d)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (start : ∀ u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔ (W x).starts f u)
    (edge : ∀ u v,heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W x).link f u v)
    (s : Data.FormalEnd (S x) d) :
    heads.choiceHit x choice f s ↔ Oracle.Propagation.closure (heads.pointFreeSeed live bond x)
      (heads.pointStep live bond x) (heads.choicePoint x choice s) := by
  have compare (u : (W x).Point) := heads.point_closure_numbered x (heads.pointFreeSeed live bond x)
    (heads.pointStep live bond x) ((W x).starts f) ((W x).link f) start edge
    (fun _ h => heads.point_seed_present live bond h)
    (fun _ _ h => heads.point_step_present_right live bond h) u
  constructor
  · rintro ⟨u,number,hit⟩
    rw [← number]
    exact (compare u).mpr hit
  · intro reached
    have present : heads.pointPresent x (heads.choicePoint x choice s) :=
      Oracle.Propagation.least (heads.pointFreeSeed live bond x) (heads.pointStep live bond x)
        ⟨fun _ h => heads.point_seed_present live bond h,
         fun _ _ _ h => heads.point_step_present_right live bond h⟩ _ _ reached
    obtain ⟨u,number⟩ := heads.encodePoint_onto_present x (heads.choicePoint x choice s) present
    refine ⟨u,number,?_⟩
    apply (compare u).mp
    rwa [number]

end Holant.Oracle.Modular.TerminalProjectors
