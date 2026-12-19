import Holant.MachineTransitionTape

/-!
# Transfer multiplication and the support predicate in the bit model

All coefficients use the scalar names of the evaluation field. The
test compares the partial trace to the zero matrix entry by entry.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open ClassicalSum.Cycle Encoding

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x, Field (K x)] {e : Index K}
variable {b d : ℕ} (g : e.RingOps false (fun _ => True) enc)
variable {M N : ∀ x, Box d (K x)}
abbrev Boxes (enc : X → Word) {K : X → Type} (e : Index K) (M : ∀ x, Box d (K x)) :=
  Tape enc (fun x => boxCode (e.scalar x)) M
abbrev Keys (enc : X → Word) {K : X → Type} (e : Index K) (A : ∀ x, Key b d (K x)) :=
  Tape enc (fun x => keyCode (e.scalar x)) A

omit [∀ x, Field (K x)] in
theorem enterBox (h : Boxes enc e M)
    {i j k l : X → Fin d} (hi : Counts enc (fun x => (i x).val))
    (hj : Counts enc (fun x => (j x).val)) (hk : Counts enc (fun x => (k x).val))
    (hl : Counts enc (fun x => (l x).val)) :
    e.Item false (fun _ => True) enc (fun x => M x (i x,j x) (k x,l x)) := by
  have u : Tape enc (fun x => Tape.matrixCode (e.scalar x)) (fun x => flat (M x)) := h
  have a := u.matrixAt (i := fun x => finProdFinEquiv (i x,j x))
    (j := fun x => finProdFinEquiv (k x,l x))
    (hj.add ((Unary.const _ d).mul hi)) (hl.add ((Unary.const _ d).mul hk))
  exact (Tape.item (e := e) a).cong (fun _ => by simp [flat])

include g

theorem boxMul (h : Boxes enc e M) (u : Boxes enc e N) :
    Boxes enc e (fun x => M x * N x) := by
  have a := g.matrixMul (M := fun x => flat (M x)) (N := fun x => flat (N x))
    (.const _ _) (.const _ _) (.const _ _) h u
  exact a.cast (fun _ => by simp [boxCode,flat_mul])

theorem traceTable (h : Boxes enc e M) :
    Tape enc (fun x => Tape.matrixCode (e.scalar x)) (fun x => partialTrace (M x)) := by
  apply Tape.matrix (.const _ _) (.const _ _)
  intro Y code r j l hr hj hl
  apply Index.Item.tape (e := e.pull r)
  simp only [partialTrace,Matrix.of_apply]
  apply (g.read r hr).sumFin (.const _ _)
  intro Z src a i ha hi
  exact enterBox (e := e.pull (r ∘ a)) (M := fun z => M (r (a z)))
    (i := i) (j := fun z => j (a z)) (k := i) (l := fun z => l (a z))
    (h.read (r ∘ a) (hr.read _ ha)) hi (hj.read _ ha) hi (hl.read _ ha)

theorem nonzero (h : Boxes enc e M) : Tests enc (fun x => partialTrace (M x) ≠ 0) := by
  have a : Tape enc (fun x => Tape.matrixCode (e.scalar x))
      (fun x => (0 : Matrix (Fin d) (Fin d) (K x))) :=
    Tape.matrix (.const _ _) (.const _ _) (fun r _ _ hr _ _ => (g.zero.read _ hr).tape)
  exact ((traceTable g h).eq a (fun x => Tape.matrix_inj (e.scalar_unique x))).not

theorem keyBound :
    ∃ m, PolyCost (fun x => (enc x).length) m ∧
      ∀ x (u : Key b d (K x)), (keyCode (e.scalar x) u).length ≤ m x :=
  ⟨fun x => keySize b d (e.length x),
    (PolyCost.const _ b).field ((PolyCost.const _ b).field
      ((PolyCost.const _ (d*d)).array ((PolyCost.const _ (d*d)).array g.clock.size))),
    fun x => bound _ (e.scalar_size x)⟩

end Holant.Oracle.Transfer
