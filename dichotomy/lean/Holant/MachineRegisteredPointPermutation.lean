import Holant.MachineRegisteredSharedLine

/-! Numerical eigenlines are enumerated only up to permutation. The
physical catalogue may use that ordering separately in every sector.
Permutation changes the line number and preserves the block tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet Channel.Filtration.Physical

variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

abbrev PointBlocks := ∀ c,Fin (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length
abbrev PointLines := ∀ k,Fin (keys (l := d^2) heads.P heads.pointCount x k).length
abbrev PointOrder := ∀ c t j, Equiv.Perm (Fin (heads.pointCount x c t j))

variable (line : heads.PointOrder x)

def namePermutation (k : (S x).C × Fin d) : Equiv.Perm (LineName heads.P heads.pointCount x k) :=
  Equiv.sigmaCongrRight fun i => line k.1 k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i)

def pointPermutation (k : (S x).C × Fin d) :
    Equiv.Perm (Fin (keys (l := d^2) heads.P heads.pointCount x k).length) :=
  let e := heads.pointNameEquiv x pop k
  (e.trans (heads.namePermutation x line k)).trans e.symm

omit [∀ x,Fintype (J x)] in
theorem pointPermutation_eq (k : (S x).C × Fin d)
    (j : Fin (keys (l := d^2) heads.P heads.pointCount x k).length) :
    let o := heads.pointNameEquiv x pop k j
    heads.pointNameEquiv x pop k (heads.pointPermutation x pop line k j) =
      ⟨o.1,line k.1 k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ o.1) o.2⟩ :=
  (heads.pointNameEquiv x pop k).apply_symm_apply
    (heads.namePermutation x line k (heads.pointNameEquiv x pop k j))

def permuteRow (u : heads.PointLines x) : heads.PointLines x :=
  fun k => heads.pointPermutation x pop line k (u k)

variable {w : ℕ} (bound : Fintype.card D ≤ w)

def pointAligned (q : heads.PointBlocks x) (u : heads.PointLines x) : Prop :=
  ∀ k,SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (u k)

def siteAligned (q : heads.PointBlocks x) (u : heads.PointLines x) (v : (S x).W) : Prop :=
  ∀ i : (S x).I v, ∀ t : Fin d,
    let c := edge (S x).pin v i
    SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ (c,t) (u (c,t))

omit [(x : X) → Fintype (J x)] in
theorem sameSector_permute (q : heads.PointBlocks x) (u : heads.PointLines x) (k : (S x).C × Fin d) :
    SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (heads.permuteRow x pop line u k) ↔
    SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (u k) := by
  have eq (j : Fin (keys (l := d^2) heads.P heads.pointCount x k).length) :
      SameSector (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k j ↔
        (heads.pointNameEquiv x pop k j).1 = q k.1 :=
    sameSector_union (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
      (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k) j
  rw [eq,eq,permuteRow,heads.pointPermutation_eq]

omit [(x : X) → Fintype (J x)] in
theorem pointAligned_permute (q : heads.PointBlocks x) (u : heads.PointLines x) :
    heads.pointAligned x bound q (heads.permuteRow x pop line u) ↔ heads.pointAligned x bound q u :=
  forall_congr' (heads.sameSector_permute x pop line bound q u)

omit [(x : X) → Fintype (J x)] in
theorem siteAligned_permute (q : heads.PointBlocks x) (u : heads.PointLines x) (v : (S x).W) :
    heads.siteAligned x bound q (heads.permuteRow x pop line u) v ↔ heads.siteAligned x bound q u v :=
  forall_congr' fun i => forall_congr' fun t =>
    heads.sameSector_permute x pop line bound q u (edge (S x).pin v i,t)

def permutedCatalog (code : heads.DirectCodes x) : Display.Catalog (model x).model.restart.pool
    (fun k : (S x).C × Fin d => Fin (keys (l := d^2) heads.P heads.pointCount x k).length) where
  A _ := D × D
  P k := Pauli.Physical.matrices
    ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1))
  E k := (heads.directLineCatalog x pop code).E k ∘ heads.pointPermutation x pop line k
  code k := ((heads.directLineCatalog x pop code).code k).rename (heads.pointPermutation x pop line k)

omit [(x : X) → Fintype (J x)] in
theorem permutedCatalog_reads (code : heads.DirectCodes x) (k : (S x).C × Fin d) :
    Display.Reads (model x).model.restart.pool
      ((heads.permutedCatalog x pop line code).P k) ((heads.permutedCatalog x pop line code).E k)
      ((heads.physicalCatalog x).P k.1) ((heads.physicalCatalog x).E k.1)
      (Sigma.fst ∘ heads.pointNameEquiv x pop k) := by
  have h := (heads.directLineCatalog_reads x pop code k).rename (heads.pointPermutation x pop line k)
  have eq : (Sigma.fst ∘ heads.pointNameEquiv x pop k) ∘ heads.pointPermutation x pop line k =
      Sigma.fst ∘ heads.pointNameEquiv x pop k := by
    funext j
    simp only [Function.comp_apply,heads.pointPermutation_eq]
  rw [eq] at h
  exact h

end Holant.Oracle.Modular.TerminalProjectors
