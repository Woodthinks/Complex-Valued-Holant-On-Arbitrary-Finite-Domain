import Holant.ScalarCoverPointPort
import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ResidueTerminalMaskBook
import Holant.ResidueTerminalScalar
import Holant.MachineTerminalPortCompressLive

/-! Compare the independently labelled numerical visit with its actual
physical row through the canonical mask frames at the same place. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl
  Oracle.Transfer Oracle.Tour Oracle.Book Descent Many.Restart Pauli
  Pauli.Sites.Selection UniformNormalMenus
open scoped Classical

theorem portCompress_live_map {I D K R : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [Field K] [Field R] {A : I → Type} (φ : K →+* R)
    (side : I → Bool) (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (f : (I → D) → K) :
    portCompress side U V f ≠ 0 ↔
      portCompress side (fun i => (U i).map φ) (fun i => (V i).map φ) (φ ∘ f) ≠ 0 := by
  have eq (t : ∀ i,A i) :
      φ (portCompress side U V f t) =
        portCompress side (fun i => (U i).map φ) (fun i => (V i).map φ) (φ ∘ f) t := by
    change φ (∑ y : I → D,(∏ i,portWrite side U V i (t i) (y i)) * f y) =
      ∑ y : I → D,(∏ i,portWrite side (fun j => (U j).map φ)
        (fun j => (V j).map φ) i (t i) (y i)) * φ (f y)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_mul,map_prod]
    apply congrArg (· * φ (f y))
    apply Finset.prod_congr rfl
    intro i _
    unfold portWrite
    split <;> rfl
  constructor <;> intro h zero <;> apply h <;> funext t
  · apply φ.injective
    rw [eq,zero]
    exact (map_zero φ).symm
  · rw [← eq,zero]
    exact map_zero φ

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "site" => (fun q : Q => ((S q.origin).formalIncidence q.start).1)
local notation "root" => (fun q : Q => q.origin)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨w.1.origin,w.2⟩ : Data.HeadRequest S))
local instance (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)

omit [(x : X) → Fintype (J x)] in
/-- Every local incidence selects its own physical block. The two
incidences of a self-loop may therefore carry distinct labels. -/
theorem visit_compressed_live_iff_physical (q : Q)
    (a : (model q.origin).model.scan.Selection.LabelsAt (site q))
    (labels : (heads.visitPhysicalRows q a).val = q.labels) :
    heads.visitCompressedLive joint q ↔
      (model q.origin).model.scan.Selection.ketAt
        ((model q.origin).model.scan.r.updated (model q.origin).model.scan.adjusted
          (book q.origin).original) (site q) a ≠ 0 := by
  let x := q.origin
  let m := model x
  let n := m.model
  let v := site q
  let F' : SectorFrames ((Data.wireIndex (S ∘ root)).inspect (Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc)) ((l.pull root).pull Sigma.fst) (fun w => heads.P (up w)) := joint.sectors.read up heads.visitAllPortAccess
  let head (i : (S x).I v) : Data.HeadRequest S := ⟨x,edge (S x).pin v i⟩
  let label (i : (S x).I v) : Cut.Used (heads.P (head i)) :=
    heads.localBlockEquiv x v i (a i)
  let mask (i : (S x).I v) : D → Prop :=
    n.placement.plan.mask (edge (S x).pin v i)
      ((n.placement.viewed.rename ⟨v,i⟩).block (a i))
  let U (i : (S x).I v) : Matrix D {t : D // mask i t} (Ω x) :=
    Controlled.inc (Ω x) (Function.Embedding.subtype (mask i))
  let V (i : (S x).I v) : Matrix {t : D // mask i t} D (Ω x) := (U i)ᵀ
  let Y (i : (S x).I v) := (F'.U ⟨q,edge (S x).pin v i⟩ (q.labels i)).map (θ x).toRingHom
  let Z (i : (S x).I v) := (F'.V ⟨q,edge (S x).pin v i⟩ (q.labels i)).map (θ x).toRingHom
  let P (i : (S x).I v) : Matrix D D (Ω x) := Matrix.diagonal (fun t => if mask i t then 1 else 0)
  have numbered (i : (S x).I v) : (label i).val = q.labels i := by
    have eq := congrFun labels i
    exact eq
  have tag (i : (S x).I v) : heads.tag (head i) (label i) =
      (n.placement.viewed.rename ⟨v,i⟩).block (a i) := by
    exact heads.portTag_eq x v i (a i)
  have uv (i : (S x).I v) : U i * V i = P i := by
    have eq := congrArg (fun M => M.map n.place.reduce) (maskFrame_project n.place (mask i))
    rw [Matrix.map_mul,maskFrame_residue,maskFrameV,Matrix.transpose_map,
      maskFrame_residue] at eq
    refine eq.trans ?_
    ext t s
    by_cases h : t = s <;> simp [P,h]
  have vu (i : (S x).I v) : V i * U i = 1 := by
    exact Controlled.inc_left (K := Ω x) (Function.Embedding.subtype (mask i))
  have yz (i : (S x).I v) : Y i * Z i =
      (m.gauge (edge (S x).pin v i)).val * P i * (m.gauge (edge (S x).pin v i)).inv := by
    unfold Y Z
    rw [← Matrix.map_mul,F'.projection]
    have h := heads.sector_at_head (head i) (label i)
    rw [tag i,numbered i] at h
    exact h
  have zy (i : (S x).I v) : Z i * Y i = 1 := by
    unfold Y Z
    rw [← Matrix.map_mul,F'.inverse]
    exact map_one (θ x).toRingHom.mapMatrix
  have gauge := portCompress_change_scaled_nonzero
    (fun i => Physical.dual (S x).pin v i) (fun i => m.gauge (edge (S x).pin v i))
    U V Y Z P uv (by
      intro i
      refine (vu i).trans ?_
      ext t s
      by_cases h : t = s <;> simp [Matrix.one_apply,h]) yz (by
      intro i
      refine (zy i).trans ?_
      ext t s
      by_cases h : t = s <;> simp [Matrix.one_apply,h]) (m.scale v) (m.scaleLive v)
    (Descent.reduce n.place n.actualPrimal v)
  have input : (fun t => θ x (algebraMap (K x) (J x) ((S x).table v t))) =
      m.scale v • (kron (portGauge (fun i => Physical.dual (S x).pin v i)
        (fun i => m.gauge (edge (S x).pin v i))) *ᵥ Descent.reduce n.place n.actualPrimal v) := by
    have coeff : (fun t => θ x (algebraMap (K x) (J x) ((S x).table v t))) =
        (algebraMap (K x) (Ω x)) ∘ (z x).2 v := funext fun _ => (θ x).commutes _
    have mat : Channel.Filtration.Local.plain (Physical.atVertex (Many.ends (G x)) m.gauge v) =
        portGauge (fun i => Physical.dual (S x).pin v i)
          (fun i => m.gauge (edge (S x).pin v i)) := by
      funext i
      unfold Channel.Filtration.Local.plain Physical.atVertex
      change (if Physical.dual (S x).pin v i then Channel.Filtration.Triangular.flip ((m.gauge (edge (S x).pin v i))⁻¹) else m.gauge (edge (S x).pin v i)).val = _
      by_cases b : Physical.dual (S x).pin v i <;> simp only [portGauge,b,ite_true,ite_false,
        Bool.false_eq_true]
      rfl
    refine (coeff.trans (m.native_input v)).trans ?_
    rw [mat]
    rfl
  have numerical : heads.visitCompressedLive joint q ↔
      portCompress (fun i => Physical.dual (S x).pin v i) Y Z
        (fun t => θ x (algebraMap (K x) (J x) ((S x).table v t))) ≠ 0 := by
    let _ : ∀ y : Q,Algebra ((S ∘ root) y).K (J y.origin) := fun y => inferInstanceAs (Algebra (K y.origin) (J y.origin))
    have raw := Data.terminalPortSectorValue_live_iff_compress («S» := S ∘ root) (L := fun q => J q.origin) (f := l.pull root) F' site (fun q => q.labels) q
    change (∃ digits,Data.terminalPortSectorValue («S» := S ∘ root) (L := fun q => J q.origin) (f := l.pull root) F' site (fun q => q.labels) q digits ≠ 0) ↔ _
    rw [raw]
    exact portCompress_live_map (θ x).toRingHom _ _ _ _
  have maskEq : portCompress (fun i => Physical.dual (S x).pin v i) U V
      (Descent.reduce n.place n.actualPrimal v) = incidenceMaskCompress (I := ports (G x)) (K := Ω x) v mask
        (Descent.reduce n.place n.actualPrimal v) := by
    unfold portCompress incidenceMaskCompress
    have side : portWrite (fun i => Physical.dual (S x).pin v i) U V = V := by
      funext i
      unfold portWrite
      exact ite_self _
    rw [side]
    rfl
  rw [numerical,input,gauge,maskEq]
  exact (book x).incidence_mask_live_iff v a

end Holant.Oracle.Modular.TerminalProjectors
