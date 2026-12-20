import Holant.ScalarCoverProbeAction

/-! Ordered products of probed columns. Each letter can use a
different nonzero column, with one shared choice for all its entries. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Oracle.Chart.Transfer JointFrame Descent
open scoped Classical

variable {D I X : Type} [Fintype D] [DecidableEq D] {R L : X → Type}
  [∀ x,Field (R x)] [∀ x,Field (L x)] {enc : X → Oracle.Word} {e : Index R}

private theorem probePort_face (s : Bool) (A : I → Channel.Op D) (l₀ : List (I)) :
    Many.Local.faceAction s (l₀.map A).prod = (l₀.map (fun t => Many.Local.faceAction s (A t))).prod := by
  induction l₀ with
  | nil =>
    cases s <;> simp [Many.Local.faceAction]
  | cons t xs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← ih]
    cases s
    · rfl
    · change (_ * _ : Matrix D D ℂ).map star = _ * _
      exact Matrix.map_mul (f := starRingEnd ℂ)


private theorem probePort_read_list (ops : e.RingOps false (fun _ => True) enc)
    (B : I → ∀ x,Matrix D D (R x)) (read : ∀ i,MatRead enc e (B i))
    (t : List I) :
    MatRead enc e (fun x => (t.map (fun i => B i x)).prod) := by
  induction t with
  | nil => exact MatRead.one ops D
  | cons i s ih => exact MatRead.mul ops (read i) ih

theorem probe_column_list [Nonempty D] (ops : e.RingOps false (fun _ => True) enc)
    (ν : ∀ x,Place (L x)) (φ : ∀ x,R x →+* L x) (a : ∀ x,ChartFrame D D (L x))
    (side : X → Bool) (Q : I → ∀ x,Relay.Label D (R x))
    (A : X → I → Channel.Op D) (t : List I)
    (read : ∀ i,MatRead enc e (Q i))
    (lifts : ∀ i x,Q i x ≠ 0 ∧
      ∀ z,probeColumn (Q i x) z ≠ 0 → ProbeLift (ν x) (φ x) (probeFrame (side x) (a x))
        (Many.Local.faceAction (side x) (A x i)) (probeColumn (Q i x) z)) :
    ∃ B : ∀ x,Matrix D D (R x),MatRead enc e B ∧ ∀ x,
      ProbeLift (ν x) (φ x) (probeFrame (side x) (a x))
        (Many.Local.faceAction (side x) (t.map (A x)).prod) (B x) := by
  choose z nz known using fun i => probe_read_columns ops (Q i) (read i) (fun x => (lifts i x).1)
  let B := fun i x => probeColumn (Q i x) (z i x)
  refine ⟨_,probePort_read_list ops B known t,fun x => ?_⟩
  rw [probePort_face]
  exact ProbeLift.list_prod (F:=fun i => Many.Local.faceAction (side x) (A x i))
    (T:=fun i => B i x) (fun i => (lifts i x).2 (z i x) (nz i x)) t

end Holant.Oracle.Chart.Weyl
