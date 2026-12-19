import Holant.MachineRegisterSource

/-!
# Read access to an uncoordinatized Pauli fibre

The equality tensors, unlike the individual labels or the dual
vectors, are provided by the machine. Only one matrix entry per
address is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Oracle Oracle.Chart Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

abbrev order {K : Type} [Field K] (S : Source K) (i : Fin S.v) (j : Fin (S.r i)) :
    Port S.p S.D i j ≃ Fin (Fintype.card (Port S.p S.D i j)) :=
  Fintype.equivFin _

variable {X : Type} {enc : X → Word} {K Ω L : X → Type} [∀ x, Field (K x)]
  {e : Index K} {R : ∀ x, Source (K x)} {d w n : ℕ}
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]

structure Access (enc : X → Word) (e : Index K) (R : ∀ x, Source (K x)) : Prop where
  wires : Counts enc (fun x => (R x).n)
  gates : Counts enc (fun x => (R x).v)
  width : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).n),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => Fintype.card ((R (t y)).D (i y)))
  arity : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (R (t y)).r (i y))
  endAt : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (j : ∀ y, Fin ((R (t y)).r (i y))),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (j y).val) →
    Counts code (fun y => ((R (t y)).p ⟨i y,j y⟩).1.val) ∧
    Known false (fun _ => True) code (fun y => ((R (t y)).p ⟨i y,j y⟩).2)
  scalar : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).scale (i y))
  ket : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (u : ∀ y, Mixed.State (R (t y)).p (R (t y)).D (i y)),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Positions code (fun y => order (R (t y)) (i y)) u →
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).f (i y) (u y))

abbrev wireIndex (R : ∀ x, Source (K x)) := Index.ordinal (fun x => (R x).n)
abbrev Wire (R : ∀ x, Source (K x)) := Σ x, Fin (R x).n

def Observed (enc : X → Word) (e : Index K) (R : ∀ x, Source (K x)) :=
  Table.Copies ((wireIndex R).inspect enc) (e.pull Sigma.fst)
    (D := fun a : Wire R => (R a.1).D a.2) (I := fun a : Wire R => (R a.1).I a.2)
    (fun a => (R a.1).Q a.2)

theorem observed (h : ∀ x, (R x).Valid d w (Ω x))
    (read : MatRead ((wireIndex R).inspect enc) (e.pull Sigma.fst)
      (fun a : Wire R => Cut.copy (Propagation.pack ((h a.1).width a.2) ∘ (R a.1).Q a.2))) :
    Observed enc e R := by
  let _ : ∀ a : Wire R, Fintype ((R a.1).D a.2) := fun a => (R a.1).df _
  let _ : ∀ a : Wire R, Fintype ((R a.1).I a.2) := fun a => (R a.1).tags _
  exact Propagation.copies (Q := fun a : Wire R => (R a.1).Q a.2)
    (fun a => (h a.1).width a.2) read

variable [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  {f : Index L} {p : X → ℕ} [∀ x, CharP (L x) (p x)]

theorem Access.choose (z : Access enc e R) (h : ∀ x, (R x).Valid d w (Ω x))
    (obs : Observed enc e R)
    (bound : Adequate d K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x)) (hp : ∀ x, d < p x) :
    ∃ u : ∀ a : Wire R, Table d ((R a.1).D a.2) (L a.1),
      Table.Window ((wireIndex R).inspect enc) (f.pull Sigma.fst)
        (D := fun a : Wire R => (R a.1).D a.2) u ∧
      ∀ a : Wire R, Fintype.card (u a).tag.2.T ≤ Fintype.card ((R a.1).D a.2) ∧
        (u a).Fits ((R a.1).change (algebraMap (K a.1) (L a.1)) a.2) := by
  let _ : ∀ a : Wire R, Fintype ((R a.1).D a.2) := fun a => (R a.1).df _
  let _ : ∀ a : Wire R, Fintype ((R a.1).I a.2) := fun a => (R a.1).tags _
  let _ : ∀ a : Wire R, Nonempty ((R a.1).D a.2) := fun a => (R a.1).dn _
  let _ : ∀ a : Wire R, DecidableEq ((R a.1).D a.2) := fun a => (R a.1).de _
  let t : Wire R → X := Sigma.fst
  have ht := (wireIndex R).origin (enc := enc) (ε := false) (ok := fun _ => True)
  exact Table.varying (D := fun a : Wire R => (R a.1).D a.2)
    (I := fun a : Wire R => (R a.1).I a.2) (p := p ∘ t)
    (Q := fun a => (R a.1).Q a.2)
    (fun a => (h a.1).width a.2) (z.width t Sigma.snd ht (wireIndex R).element)
    (bound.read t) (g.read t ht) (fun a => hd a.1) (fun a => hp a.1)
    (fun a => (h a.1).size a.2) (fun a => (h a.1).cut a.2) obs (fun a => (h a.1).app a.2)

end Holant.Quadratic.Mixed.WeylNetwork.Source
