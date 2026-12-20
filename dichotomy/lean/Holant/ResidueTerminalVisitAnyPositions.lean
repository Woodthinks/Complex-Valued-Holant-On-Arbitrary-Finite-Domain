import Holant.ResidueTerminalVisitExit
import Holant.ResidueTerminalPointEncoding
import Holant.MachineRouteFormalWireRead

/-! Active independently labelled visits decode both formal ends to
actual physical local slots, including distinct loop incidences. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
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
theorem visit_source_point_present (q : Q) (active : heads.visitActive q)
    (sectors : heads.visitPortSectorsLive q) :
    heads.pointPresent q.origin (q.start,visitSource q) := by
  constructor
  · have sector := sectors ((S q.origin).visitPort q.start)
    change heads.P ⟨q.origin,(S q.origin).formalWire q.start⟩ (visitSource q) ≠ 0
    rw [← (S q.origin).visitPort_edge]
    exact sector
  · exact active.2.1

omit [(x : X) → Fintype (J x)] in
theorem visit_physical_positions (q : Q) (active : heads.visitActive q)
    (sectors : heads.visitPortSectorsLive q) :
    let x := q.origin
    let site := ((S x).formalIncidence q.start).1
    ∃ (i j : (model x).model.scan.Selection.Positions site),i ≠ j ∧
      q.start = routeFormalEnd (model := model) x ⟨⟨site,i.1⟩,i.2⟩ ∧
      Data.formalFlip q.finish = routeFormalEnd (model := model) x ⟨⟨site,j.1⟩,j.2⟩ := by
  let x := q.origin
  let site := ((S x).formalIncidence q.start).1
  let W := (model x).model.scan.Selection
  obtain ⟨u,hu⟩ := heads.encodePoint_onto_present x (q.start,visitSource q)
    (heads.visit_source_point_present q active sectors)
  obtain ⟨v,hv⟩ := heads.encodePoint_onto_present x (Data.formalFlip q.finish,visitTarget q)
    (heads.visit_exit_point_present q active sectors)
  have start : (heads.encodePoint x u).1 = q.start := congrArg Prod.fst hu
  have stop : (heads.encodePoint x v).1 = Data.formalFlip q.finish := congrArg Prod.fst hv
  have place (a : W.Point) (v : (S x).W) (ha : a.1.1 = v) :
      ∃ i : W.Positions v, (heads.encodePoint x a).1 =
        routeFormalEnd (model := model) x ⟨⟨v,i.1⟩,i.2⟩ := by
    subst v
    exact ⟨⟨a.1.2,a.2.2⟩,rfl⟩
  have incidence (a : W.Point) : a.1.1 = ((S x).formalIncidence (heads.encodePoint x a).1).1 :=
    (congrArg Sigma.fst (routeFormalEnd_incidence (model := model) x ⟨a.1,a.2.2⟩)).symm
  have usite : u.1.1 = site := (incidence u).trans
    (congrArg (fun t => ((S x).formalIncidence t).1) start)
  have vsite : v.1.1 = site := (incidence v).trans
    ((congrArg (fun t => ((S x).formalIncidence t).1) stop).trans active.1.1.symm)
  obtain ⟨i,hi⟩ := place u site usite
  obtain ⟨j,hj⟩ := place v site vsite
  have first := start.symm.trans hi
  have second := stop.symm.trans hj
  have different : i ≠ j := by
    intro same
    apply active.1.2
    rw [first,second,same]
  exact ⟨i,j,different,first,second⟩

end Holant.Oracle.Modular.TerminalProjectors
