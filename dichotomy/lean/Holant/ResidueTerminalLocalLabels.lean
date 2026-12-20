import Holant.ResidueTerminalPointEncoding

/-! A local physical row and its independently chosen terminal-sector
numbers carry the same information, including both ends of a loop. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli
  Pauli.Sites.Selection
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
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "W" => (model x).model.scan.Selection

def localHead (v : Fin (G x).vertices) (i : ports (G x) v) : Data.HeadRequest S :=
  ⟨x,(Many.ends (G x) ⟨v,i⟩).1⟩

def localBlockEquiv (v : Fin (G x).vertices) (i : ports (G x) v) :
    ((W).item ⟨v,i⟩).J ≃ Cut.Used (heads.P (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i)) :=
  ((model x).model.placement.viewed.rename ⟨v,i⟩).block.trans
    (heads.tag (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i)).symm

def localLabels (v : Fin (G x).vertices) :
    (W).LabelsAt v ≃ {a : ports (G x) v → Fin d //
      ∀ i,heads.P (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i) (a i) ≠ 0} := by
  refine Equiv.ofBijective
    (fun a => ⟨fun i => (heads.localBlockEquiv x v i (a i)).val,
      fun i => (heads.localBlockEquiv x v i (a i)).property⟩) ⟨?_,?_⟩
  · intro a b eq
    funext i
    apply (heads.localBlockEquiv x v i).injective
    exact Subtype.ext (congrFun (congrArg Subtype.val eq) i)
  · intro a
    let b : (W).LabelsAt v := fun i => (heads.localBlockEquiv x v i).symm ⟨a.val i,a.property i⟩
    refine ⟨b,Subtype.ext (funext fun i => ?_)⟩
    exact congrArg Subtype.val ((heads.localBlockEquiv x v i).apply_symm_apply ⟨a.val i,a.property i⟩)

omit [(x : X) → Fintype (J x)] in
theorem localLabels_number (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (slot : ((W).item ⟨v,i⟩).L.I) :
    (heads.localLabels x v a).val i = heads.routeBlockNames x ⟨⟨v,i⟩,slot⟩ (a i) := by
  rfl

end Holant.Oracle.Modular.TerminalProjectors
