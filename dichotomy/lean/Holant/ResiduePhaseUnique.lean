import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ResidueTerminalPointEncoding

/-! Trace reconstruction uses equality of both endpoints and the row.
The statement transports an arbitrary predicate on the same physical data. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Channel.Filtration.Physical Oracle.Chart
  Oracle.Tour Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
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

variable (x : X)
local notation "W" => (model x).model.scan.Selection

private theorem labels_cast {V : Type} (L : V → Type) {v w : V}
    (e : v = w) (a : L v) : HEq (e ▸ a : L w) a := by
  subst w
  rfl

omit [∀ x,Fintype (J x)] in
theorem request_labels_heq (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i j : (W).Positions v) :
    HEq (heads.physicalVisitRequest x ((W).point v a i) a j).labels
      (heads.localLabels x v a).val := by
  have site : ((S x).formalIncidence
      (routeFormalEnd (model := model) x ⟨⟨v,i.1⟩,i.2⟩)).1 = v := by
    rw [routeFormalEnd_incidence]
  exact labels_cast (fun u => (S x).I u → Fin d) site.symm (heads.localLabels x v a).val

omit [∀ x,Fintype (J x)] in
theorem visit_predicate (P : ∀ v : Fin (G x).vertices,(W).LabelsAt v →
      (W).Positions v → (W).Positions v → Prop)
    (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i j : (W).Positions v)
    (w : Fin (G x).vertices) (b : (W).LabelsAt w) (r s : (W).Positions w)
    (same : HEq (heads.localLabels x v a).val (heads.localLabels x w b).val)
    (first : routeFormalEnd (model := model) x ⟨⟨v,i.1⟩,i.2⟩ =
      routeFormalEnd (model := model) x ⟨⟨w,r.1⟩,r.2⟩)
    (last : routeFormalEnd (model := model) x ⟨⟨v,j.1⟩,j.2⟩ =
      routeFormalEnd (model := model) x ⟨⟨w,s.1⟩,s.2⟩)
    (known : P w b r s) : P v a i j := by
  have f := routeFormalEnd_injective (model := model) x first
  have g := routeFormalEnd_injective (model := model) x last
  have vw : v = w := congrArg (fun p => p.1.1) f
  subst w
  have ab := (heads.localLabels x v).injective (Subtype.ext (eq_of_heq same))
  subst b
  rcases i with ⟨i,ii⟩
  rcases r with ⟨r,rr⟩
  rcases j with ⟨j,jj⟩
  rcases s with ⟨s,ss⟩
  cases f
  cases g
  exact known

end Holant.Oracle.Modular.TerminalProjectors
