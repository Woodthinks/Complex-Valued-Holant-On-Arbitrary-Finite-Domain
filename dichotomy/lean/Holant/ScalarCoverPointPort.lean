import Holant.ResidueTerminalLocalLabels

/-! The numerical tag of a port is equal to the renamed block.
Retype the words and the individual letters along that equality once. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)


variable (x : X) (v : Fin (G x).vertices) (i : ports (G x) v)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "place₀" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "rename₀" => ((B).rename ⟨v,i⟩)
local notation "source₀" => ((W).item ⟨v,i⟩)
local notation "target₀" => ((terminalHead model (place₀)).U)
variable (j : ((model x).model.scan.Selection.item ⟨v,i⟩).J)
local notation "tag₀" => (heads.tag (place₀) (heads.localBlockEquiv x v i j))

theorem portTag_eq :
    heads.tag (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
      (heads.localBlockEquiv x v i j) = ((model x).model.placement.viewed.rename ⟨v,i⟩).block j :=
  (heads.tag (place₀)).apply_symm_apply _

def portCell (t : (source₀).L.I) :
    (source₀).L.T j t ≃ (target₀).L.T (tag₀) ((rename₀).axis t) :=
  ((rename₀).cell j t).trans
    (Equiv.cast (congrArg (fun k => (target₀).L.T k ((rename₀).axis t))
      (heads.portTag_eq x v i j).symm))

def portWords : Config ((source₀).L.T j) ≃ Config ((target₀).L.T (tag₀)) :=
  ((rename₀).words j).trans
    (Equiv.cast (congrArg (fun k => Config ((target₀).L.T k)) (heads.portTag_eq x v i j).symm))

theorem portCell_heq (t : (source₀).L.I) (z : (source₀).L.T j t) :
    HEq (heads.portCell x v i j t z) z :=
  (cast_heq _ _).trans ((rename₀).on_cell j t z)

theorem portWords_reads (y : Config ((source₀).L.T j)) (t : (source₀).L.I) :
    heads.portWords x v i j y ((rename₀).axis t) = heads.portCell x v i j t (y t) := by
  have transport {A I : Type} {Y : A → I → Type} {k l : A} (h : k = l)
      (w : Config (Y k)) (r : I) :
      (Equiv.cast (congrArg (fun a => Config (Y a)) h) w) r =
        Equiv.cast (congrArg (fun a => Y a r) h) (w r) := by
    subst l
    rfl
  exact (transport (Y:=(target₀).L.T) (heads.portTag_eq x v i j).symm
    ((rename₀).words j y) ((rename₀).axis t)).trans
      (congrArg (Equiv.cast (congrArg (fun a => (target₀).L.T a ((rename₀).axis t))
        (heads.portTag_eq x v i j).symm)) ((rename₀).reads j y t))

theorem portWords_index (y : Config ((source₀).L.T j)) :
    (⟨(tag₀),heads.portWords x v i j y⟩ : (target₀).Index) = (rename₀).index ⟨j,y⟩ :=
  Sigma.ext (heads.portTag_eq x v i j) (cast_heq _ _)

theorem portWords_same (y : Config ((source₀).L.T j)) :
    (model x).model.placement.plan.loc (place₀).2 ⟨(tag₀),heads.portWords x v i j y⟩ =
      (B).loc ⟨v,i⟩ ⟨j,y⟩ :=
  congrArg ((model x).model.placement.plan.loc (place₀).2) (heads.portWords_index x v i j y)

theorem portCell_digit (t : (source₀).L.I) (z : (source₀).L.T j t) :
    (@Fintype.equivFin _ ((target₀).L.dim (tag₀) ((rename₀).axis t))
      (heads.portCell x v i j t z)).val =
      (@Fintype.equivFin _ ((target₀).L.dim ((rename₀).block j) ((rename₀).axis t))
        ((rename₀).cell j t z)).val := by
  have transport {A : Type} (Y : A → Type) [∀ a,Fintype (Y a)] {k l : A} (h : k = l)
      (u : Y k) :
      (Fintype.equivFin _ (Equiv.cast (congrArg Y h) u)).val = (Fintype.equivFin _ u).val := by
    subst l
    rfl
  exact @transport (target₀).J (fun a => (target₀).L.T a ((rename₀).axis t))
    (fun a => (target₀).L.dim a ((rename₀).axis t)) _ _
    (heads.portTag_eq x v i j).symm ((rename₀).cell j t z)

end Holant.Oracle.Modular.TerminalProjectors
