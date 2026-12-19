import Holant.MachineTerminalTileCoordinates
import Holant.ScalarCoverRegisteredLifts

/-! A numerical slice at a retained pure pair sees the same pair
matrix after the terminal per-slot gauge. A nonzero slice may use any
completion of the other terminal slot coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Chart.Weyl

open Matrix Pauli.Change
open Pauli.Change.Bundle (one view)
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j)

abbrev PairRest := Slice D ({i,j}ᶜ : Finset I)

private def pairPorts : Bundle D {i,j} (D i × D j) :=
  (one D j).add i (by simpa using different)

def pairWord : Config D ≃ (D i × D j) × PairRest (D:=D) i j :=
  (pairPorts (D:=D) i j different).split (view D {i,j}ᶜ) rfl

omit [(i : I) → Fintype (D i)] in
theorem pairWord_coordinates (a : D i) (b : D j) (z : PairRest (D:=D) i j) :
    let y := (pairWord (D:=D) i j different).symm ((a,b),z)
    y i = a ∧ y j = b ∧ ∀ l : ({i,j}ᶜ : Finset I), y l.val = z l := by
  obtain ⟨left,right⟩ := (pairPorts (D:=D) i j different).read_split (view D {i,j}ᶜ) rfl (a,b) z
  exact ⟨congrArg Prod.fst left,congrArg Prod.snd left,congrFun right⟩

def readPairColumn (f : Config D → K) (z : PairRest (D:=D) i j) : Matrix (D i) (D j) K :=
  fun a b => f ((pairWord (D:=D) i j different).symm ((a,b),z))

include different in
omit [(i : I) → Fintype (D i)] in
theorem register_pair_factor (f : Config D → K) (M : Matrix (D i) (D j) K) (base : Config D)
    (live : M (base i) (base j) ≠ 0)
    (cut : ∀ x y, (∀ t, t ≠ i → t ≠ j → x t = y t) → f x * M (y i) (y j) = f y * M (x i) (x j)) :
    ∃ s : PairRest (D:=D) i j → K, ∀ x, f x = M (x i) (x j) * s (fun t => x t.val) := by
  let p := pairWord (D:=D) i j different
  let aux (z : PairRest (D:=D) i j) := p.symm ((base i,base j),z)
  refine ⟨fun z => f (aux z) / M (base i) (base j),?_⟩
  intro x
  let y := aux (fun t => x t.val)
  obtain ⟨hi,hj,hrest⟩ := pairWord_coordinates (D:=D) i j different (base i) (base j) (fun t => x t.val)
  have same (t : I) (li : t ≠ i) (lj : t ≠ j) : x t = y t :=
    (hrest ⟨t,by simp [li,lj]⟩).symm
  have eq := cut x y same
  change y i = base i at hi
  change y j = base j at hj
  rw [hi,hj] at eq
  change f x = M (x i) (x j) * (f y / M (base i) (base j))
  rw [← mul_div_assoc,eq_div_iff live,mul_comm (M _ _) (f y)]
  exact eq

theorem readPairColumn_kron (U : ∀ l, Matrix (D l) (D l) K) (f : Config D → K)
    (M : Matrix (D i) (D j) K) (s : PairRest (D:=D) i j → K)
    (factor : ∀ x, f x = M (x i) (x j) * s (fun t => x t.val))
    (z : PairRest (D:=D) i j) :
    readPairColumn i j different (kron U *ᵥ f) z =
      ((kron (fun l : ({i,j}ᶜ : Finset I) => U l.val)) *ᵥ s) z • (U i * M * (U j)ᵀ) := by
  ext a b
  let p := pairWord (D:=D) i j different
  let x := p.symm ((a,b),z)
  obtain ⟨xi,xj,xrest⟩ := pairWord_coordinates (D:=D) i j different a b z
  let term (d : (D i × D j) × PairRest (D:=D) i j) :=
    (U i a d.1.1 * M d.1.1 d.1.2 * U j b d.1.2) *
      ((∏ l : ({i,j}ᶜ : Finset I), U l.val (z l) (d.2 l)) * s d.2)
  have regroup : (kron U *ᵥ f) x = ∑ d,term d := by
    change (∑ y : Config D, (∏ l,U l (x l) (y l)) * f y) = _
    symm
    apply Fintype.sum_equiv p.symm
    intro d
    let y := p.symm d
    obtain ⟨yi,yj,yrest⟩ := pairWord_coordinates (D:=D) i j different d.1.1 d.1.2 d.2
    have prod : (∏ l,U l (x l) (y l)) = U i a d.1.1 * U j b d.1.2 *
        ∏ l : ({i,j}ᶜ : Finset I),U l.val (z l) (d.2 l) := by
      rw [← Finset.prod_mul_prod_compl {i,j} (fun l => U l (x l) (y l)),
        Finset.prod_insert (by simpa using different),Finset.prod_singleton,← Finset.prod_coe_sort]
      change x i = a at xi
      change x j = b at xj
      change y i = d.1.1 at yi
      change y j = d.1.2 at yj
      rw [xi,xj,yi,yj]
      apply congrArg (U i a d.1.1 * U j b d.1.2 * ·)
      apply Finset.prod_congr rfl
      intro l hl
      exact congrArg₂ (U l.val) (xrest l) (yrest l)
    change y i = d.1.1 at yi
    change y j = d.1.2 at yj
    change (∀ l : ({i,j}ᶜ : Finset I), y l.val = d.2 l) at yrest
    change term d = (∏ l,U l (x l) (y l)) * f y
    rw [prod,factor y,yi,yj,funext yrest]
    unfold term
    ring
  have pair : (∑ u : D i × D j,U i a u.1 * M u.1 u.2 * U j b u.2) = (U i * M * (U j)ᵀ) a b := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    exact Finset.sum_comm
  change (kron U *ᵥ f) x = ((kron (fun l : ({i,j}ᶜ : Finset I) => U l.val)) *ᵥ s) z *
    (U i * M * (U j)ᵀ) a b
  rw [regroup,Fintype.sum_prod_type]
  simp only [term,← Finset.mul_sum,← Finset.sum_mul,pair]
  exact mul_comm _ _

theorem selectedPairColumn_projective (U : ∀ l, Matrix (D l) (D l) K)
    (f g : Config D → K) (M : Matrix (D i) (D j) K) (base : Config D)
    (live : M (base i) (base j) ≠ 0)
    (cut : ∀ x y, (∀ t, t ≠ i → t ≠ j → x t = y t) → f x * M (y i) (y j) = f y * M (x i) (x j))
    (shape : ∃ c : K, g = c • (kron U *ᵥ f))
    (z : PairRest (D:=D) i j) (chosen : readPairColumn i j different g z ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ readPairColumn i j different g z = c • (U i * M * (U j)ᵀ) := by
  obtain ⟨s,hs⟩ := register_pair_factor i j different f M base live cut
  obtain ⟨c,rfl⟩ := shape
  let t := (kron (fun l : ({i,j}ᶜ : Finset I) => U l.val) *ᵥ s) z
  have eq : readPairColumn i j different (c • (kron U *ᵥ f)) z = (c*t) • (U i * M * (U j)ᵀ) := by
    change c • readPairColumn i j different (kron U *ᵥ f) z = _
    rw [readPairColumn_kron i j different U f M s hs z,smul_smul]
  exact ⟨c*t,fun e => chosen (by rw [eq,e,zero_smul]),eq⟩

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.TerminalComparison

open Matrix Oracle.Chart.Weyl Channel.Filtration.Rigid
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Fibre K}
  {v : Fin B.reg.v} (c : TerminalComparison B Ω v)
  (z : B.Key v) (live : Pieces.head (B.data v) z ≠ 0)
  (i j : Fin (B.reg.r v)) (different : i ≠ j)
  [∀ u,Nonempty (Port B.reg.p B.reg.D v u)]

include live in
theorem retained_pair_column (M : Matrix (Port B.reg.p B.reg.D v i) (Port B.reg.p B.reg.D v j) Ω)
    (base : State B.reg.p B.reg.D v) (pivot : M (base i) (base j) ≠ 0)
    (cut : ∀ x y, (∀ t, t ≠ i → t ≠ j → x t = y t) →
      c.registered x * M (y i) (y j) = c.registered y * M (x i) (x j))
    (rest : PairRest (D:=fun i => Port B.reg.p B.reg.D v i) i j)
    (read : readPairColumn i j different ((algebraMap K Ω) ∘ Pieces.main (B.data v) z) rest ≠ 0) :
    ∃ a : Ω, a ≠ 0 ∧ readPairColumn i j different ((algebraMap K Ω) ∘ Pieces.main (B.data v) z) rest =
      a • (c.slot i * M * (c.slot j)ᵀ) := by
  obtain ⟨a,_,eq⟩ := c.retained_slice z live
  exact selectedPairColumn_projective i j different c.slot c.registered _ M base pivot cut ⟨a,eq⟩ rest read

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.TerminalComparison

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Chart.Weyl
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {Ω : Type} {f : Input ℂ D I}
  {x : Ω → ∀ v, Occupied W f v} {T : ∀ u, CoverBlock (A:=A) (F:=F) x u}
  (p : CoverRetainedPair x T)

omit [DecidableEq D] in
theorem retainedPairPort_ne : retainedPairPort x T p false ≠ retainedPairPort x T p true :=
  (W.compatibleSet f p.1.2 (x p.1.1 p.1.2).val (T p.1).ready).keptEnd_distinct p.2

variable {k : Type} [Field k] (ν : Descent.Place k) (table : IntegralRetainedTable ν x)

omit [DecidableEq D] in
theorem retainedSlice_pivot (base : RetainedPairWord p) (live : ν.reduce (table p.1 base) ≠ 0) :
    (retainedSlice ν table p base).map ν.reduce
      (base (retainedPairPort x T p false)) (base (retainedPairPort x T p true)) ≠ 0 := by
  let R := W.compatibleSet f p.1.2 (x p.1.1 p.1.2).val (T p.1).ready
  exact (congrArg ν.reduce (R.keptSlice_reference p.2 (table p.1) base)).trans_ne live

omit [DecidableEq D] in
theorem retained_terminal_column (shape : RetainedSource (T:=T) ν table)
    (base : RetainedPairWord p) (live : ν.reduce (table p.1 base) ≠ 0)
    (U : ∀ i : retained x p.1, Matrix (W.Row p.1.2 (x p.1.1 p.1.2).val i.val)
      (W.Row p.1.2 (x p.1.1 p.1.2).val i.val) k)
    (g : RetainedPairWord p → k)
    (registered : ∃ c : k, g = c • (kron U *ᵥ (ν.reduce ∘ table p.1)))
    (z : PairRest (D:=fun i : retained x p.1 => W.Row p.1.2 (x p.1.1 p.1.2).val i.val)
      (retainedPairPort x T p false) (retainedPairPort x T p true))
    (chosen : readPairColumn (retainedPairPort x T p false) (retainedPairPort x T p true)
      (retainedPairPort_ne p) g z ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ readPairColumn (retainedPairPort x T p false) (retainedPairPort x T p true)
      (retainedPairPort_ne p) g z = c • (U (retainedPairPort x T p false) *
        (retainedSlice ν table p base).map ν.reduce * (U (retainedPairPort x T p true))ᵀ) := by
  apply selectedPairColumn_projective _ _ _ U (ν.reduce ∘ table p.1) g _ base
    (retainedSlice_pivot p ν table base live) _ registered z chosen
  intro a b same
  exact retainedSlice_cut ν table p shape base live a b (fun i hi => same i (hi false) (hi true))

end Holant.Pauli.Sites.Selection.Plan.Viewed
