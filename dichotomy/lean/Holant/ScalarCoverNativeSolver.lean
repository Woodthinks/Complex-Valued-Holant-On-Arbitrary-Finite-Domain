import Holant.ScalarCoverNativeRows
import Holant.ScalarCoverSectorValues
import Holant.ExplicitApplication
import Holant.SharedTheorem

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

private theorem select_rows {U : Type} {A B C : U → Type}
    {P : ∀ u,A u → B u → C u → Prop}
    (rows : ∀ u,∃ a b c,P u a b c) :
    ∃ (a : ∀ u,A u) (b : ∀ u,B u) (c : ∀ u,C u),∀ u,P u (a u) (b u) (c u) := by
  choose a b c read using rows
  exact ⟨a,b,c,read⟩

/-- Transport a family of factorizations through the output units.
The function `factor` is the complete product of the register and pair entries. -/
private theorem scale_rows {U V X Y K : Type} [Field K]
    {D : V → Type} {Z : U → Type} {out g : ∀ v,D v → K}
    {factor : X → Y → ∀ u,Z u → K}
    (site : U → V) (word : ∀ u,Z u → D (site u))
    (units : ∃ a : V → Kˣ,∀ v z,out v z = (a v : K) * g v z)
    (rows : ∃ (c : U → Kˣ) (first : X) (last : Y),∀ u z,
      g (site u) (word u z) = (c u : K) * factor first last u z) :
    ∃ (w : U → Kˣ) (first : X) (last : Y),∀ u z,
      out (site u) (word u z) = (w u : K) * factor first last u z := by
  obtain ⟨a,output⟩ := units
  obtain ⟨c,first,last,native⟩ := rows
  refine ⟨fun u => a (site u) * c u,first,last,fun u z => ?_⟩
  exact (output (site u) (word u z)).trans
    ((congrArg ((a (site u) : K) * ·) (native u z)).trans (mul_assoc _ _ _).symm)

/-- Reindex both families of endpoint units and apply the common
local-to-global identity to the resulting matrices. -/
private theorem assemble_sector {C U M : Type} {H : Prop}
    {J : U → Type} {A B : (Σ u,J u) → Type}
    {check : M → C → Prop} {value : M → C → H → Prop}
    (read : ∀ m c h,check m c → value m c h)
    (build : (∀ p,A p) → (∀ p,B p) → M) (h : H)
    (rows : ∃ (c : C) (f : ∀ u j,A ⟨u,j⟩) (l : ∀ u j,B ⟨u,j⟩),
      check (build (fun p => f p.1 p.2) (fun p => l p.1 p.2)) c) :
    ∃ c x y,value (build x y) c h := by
  obtain ⟨c,f,l,localRows⟩ := rows
  exact ⟨c,fun p => f p.1 p.2,fun p => l p.1 p.2,read _ c h localRows⟩

section
open Lean Meta Elab

/- The sector and matrix families already contain all the binder types of
`assemble_sector`. Read them from the two statements once, so elaboration
does not have to rediscover the fibre coordinates by reducing every term
in the product. The only proof constructed here is the ordinary application
of `assemble_sector`, checked with all its arguments by the kernel. -/
elab "sector_reading% " proof:term:max table:term:max : term => do
  let read ← Term.elabTermAndSynthesize proof none
  let build ← Term.elabTermAndSynthesize table none
  if read.hasMVar || build.hasMVar || read.hasSorry || build.hasSorry then
    throwError "Expected a fully instantiated sector reading and matrix family"
  let .forallE _ firstTy restTy _ := (← whnf (← inferType build)).consumeMData
    | throwErrorAt table "Missing first endpoint family"
  let .forallE _ lastTy _ _ := restTy.consumeMData
    | throwErrorAt table "Missing last endpoint family"
  let .forallE i P x _ := firstTy.consumeMData
    | throwErrorAt table "Expected a family indexed by cover pairs"
  let .forallE j P' y _ := lastTy.consumeMData
    | throwErrorAt table "Expected a family indexed by cover pairs"
  let pairs := (← whnf P).consumeMData
  unless pairs.isAppOfArity ``Sigma 2 do throwErrorAt table "Expected a dependent pair"
  let U := pairs.getAppArgs[0]!
  let J := pairs.getAppArgs[1]!
  let A := Expr.lam i P x .default
  let B := Expr.lam j P' y .default
  forallTelescope (← whnf (← inferType read)) fun args result => do
    unless args.size == 4 do throwErrorAt proof "Expected a sector identity at fixed rows"
    let M ← inferType args[0]!
    let C ← inferType args[1]!
    let H ← inferType args[2]!
    let check ← mkLambdaFVars #[args[0]!,args[1]!] (← inferType args[3]!)
    let value ← mkLambdaFVars #[args[0]!,args[1]!,args[2]!] result
    return mkAppN (mkConst ``assemble_sector) #[C,U,M,H,J,A,B,check,value,read,build]

end

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}

variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

variable (edge : Fin G.edges → Equiv.Perm Unit)
  (x : Unit → ∀ v, Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (h : ∀ q e, ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e true
    (x (edge e q) (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e true)) =
      ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e false (x q (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e false)))
  (T : ∀ u, CoverBlock (A:=n.scan.diagonal) (F:=n.placement.slots) x u)
  (rows : IntegralRows n.place book.table x T)

private abbrev weightedPair {L R : Type} (ν : Place k)
    (P : Matrix L R ν.A) (first : L → kˣ) (last : R → kˣ) : Matrix L R k :=
  Matrix.of fun i j => (last j : k) * ν.reduce (P i j) * (first i : k)

private abbrev weightedPairs {P : Type} {L R : P → Type} (ν : Place k)
    (pure : ∀ p,Matrix (L p) (R p) ν.A)
    (first : ∀ p,L p → kˣ) (last : ∀ p,R p → kˣ) (p : P) :=
  weightedPair ν (pure p) (first p) (last p)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem weightedPairs_diagonal {P : Type} {L R : P → Type} (ν : Place k)
    (pure : ∀ p,Matrix (L p) (R p) ν.A)
    (first : ∀ p,L p → kˣ) (last : ∀ p,R p → kˣ) :
    ∀ p,sectorDiagonalAt ν (weightedPairs ν pure first last p) (pure p) := by
  exact fun p => ⟨first p,last p,fun _ _ => rfl⟩

private abbrev all_native_rows := select_rows (book.native_rows_at x T rows)

private abbrev scaled_native_rows :=
  scale_rows (U:=Unit × Fin G.vertices) (V:=Fin G.vertices) (D:=fun v => ports G v → D)
    (Z:=fun u => Config ((W).Row u.2 (x u.1 u.2).val))
    Prod.snd (fun u => (B).word u.2 (x u.1 u.2).val)
    n.output_native_units (book.all_native_rows x T rows)

private abbrev nativePairTable := weightedPairs n.place rows.val.pure

/- Exact sector evaluation. The retained register is unchanged by
the native toral weights. No nonvanishing hypothesis on the sum is needed. -/
shared_theorem native_sector_solver :=
  apply_raw% (sector_reading%
    (apply_raw% ((B).sector_values_of_product n.restart.aligned n.place book.table)
      edge y x T rows)
    (book.nativePairTable x T rows)) h (book.scaled_native_rows x T rows)

theorem nativeSector_of_rows (normalized : PureNormalization x T n.place book.table rows)
    (_det : ReducedRows x T n.place book.table rows)
    (compatible : ∀ u e, ((B).branchNetwork f).label e true
      (x (edge e u) (((B).branchNetwork f).site e true)) =
        ((B).branchNetwork f).label e false (x u (((B).branchNetwork f).site e false))) :
    Nonempty (book.NativeSector edge (fun e => (B).coverSector x ((),e))) := by
  refine (book.native_sector_solver edge x compatible T rows).elim fun c hc =>
    hc.elim fun left hl => hl.elim fun right value => ?_
  let m := book.nativePairTable x T rows left right
  have diagonal := (apply_raw% (weightedPairs_diagonal n.place rows.val.pure) left right)
  let q := fun e => (B).coverSector x ((),e)
  refine ⟨?_⟩
  kernel_exact (apply_raw%
    (SectorData.mk («B»:=B) (hal:=n.restart.aligned) (ν:=n.place) (table:=book.table)
      (edge:=edge) (y:=y) (q:=q))
    x compatible (Eq.refl q) T rows normalized m diagonal c value.1 value.2)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
