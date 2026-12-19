import Holant.ChannelFlagFrameSum
import Holant.ChannelFlagQRStep

/-!
# Coordinate spaces of a single position weight

The position coordinate set is split into its label fibers. An empty
fiber contributes no coordinates and imposes no constraint.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled
namespace Tag

open Matrix Finset Link
open scoped Classical

variable {K X D : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] (p : X → D)

abbrev Space (p : X → D) (t : D) := {x : X // p x = t}

def project (t : D) : Space p t ↪ X := Function.Embedding.subtype _

omit [Fintype D] [Fintype X] [DecidableEq X] [DecidableEq D] in
theorem value {t : D} (x : Space p t) : p (project p t x) = t := x.property

omit [Fintype D] in
theorem cuts {q : (Matrix X X K)ˣ} (h : InBlocks p q) (t : D) :
    Triangular.Iso (cutoff (project p t)) (cutoff (project p t)) q := by
  have e (i : X) : i ∈ Set.range (project p t) ↔ p i = t :=
    ⟨fun ⟨x,hx⟩ => hx ▸ value p x,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  apply Triangular.down_iso
  intro i j hij
  simp only [cutoff,e,h.1 i j hij,le_refl]

def restrict {q : (Matrix X X K)ˣ} (h : InBlocks p q) (t : D) :
    (Matrix (Space p t) (Space p t) K)ˣ := Controlled.part (project p t) (cuts p h t)

omit [Fintype D] in
theorem entry_restrict {q : (Matrix X X K)ˣ} (h : InBlocks p q) (t : D)
    (b : Bool) (x y : Space p t) :
    Fiber.entry (restrict p h t) b x y = Fiber.entry q b x.val y.val := by
  cases b
  · change corner (project p t) q.val x y = _
    rw [corner,mul_inc,inc_mul]
    rfl
  change corner (project p t) q.inv y x = _
  rw [corner,mul_inc,inc_mul]
  rfl

abbrev Pieces (K : Type) [Field K] (p : X → D) :=
  ∀ t, (Matrix (Space p t) (Space p t) K)ˣ

def assemble (a : Pieces K p) : (Matrix X X K)ˣ :=
  Sum.sumFrame (Equiv.sigmaFiberEquiv p) a

theorem assembled (a : Pieces K p) : InBlocks p (assemble p a) := by
  have e {M : Sum.Ops K (Space p)} : Sum.Inside p (Sum.glue (Equiv.sigmaFiberEquiv p) M) := by
    intro i j h
    by_contra hn
    exact h (Sum.diff (Equiv.sigmaFiberEquiv p) M hn ⟨i,rfl⟩ ⟨j,rfl⟩)
  exact ⟨e (M := fun t => (a t).val),e (M := fun t => (a t).inv)⟩

theorem entry_assemble (a : Pieces K p) (t : D) (b : Bool) (x y : Space p t) :
    Fiber.entry (assemble p a) b x.val y.val = Fiber.entry (a t) b x y := by
  cases b
  · exact Sum.same (Equiv.sigmaFiberEquiv p) (fun t => (a t).val) t x y
  · exact Sum.same (Equiv.sigmaFiberEquiv p) (fun t => (a t).inv) t y x

theorem recovered {q : (Matrix X X K)ˣ} (h : InBlocks p q) :
    assemble p (restrict p h) = q := by
  apply Units.ext
  ext i j
  by_cases hn : p i = p j
  · exact (entry_assemble p (restrict p h) _ false ⟨i,rfl⟩ ⟨j,hn.symm⟩).trans
      (entry_restrict p h _ false _ _)
  exact (not_ne_iff.mp (fun e => hn ((assembled p _).1 i j e))).trans
    (not_ne_iff.mp (fun e => hn (h.1 i j e))).symm

theorem assemble_mul (a b : Pieces K p) :
    assemble p (a*b) = assemble p a * assemble p b := by
  apply Units.ext
  change Sum.glue (Equiv.sigmaFiberEquiv p) (fun t => (a t).val * (b t).val) =
    Sum.glue (Equiv.sigmaFiberEquiv p) (fun t => (a t).val) *
      Sum.glue (Equiv.sigmaFiberEquiv p) (fun t => (b t).val)
  simp only [Sum.glue,Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal'_mul]


end Tag
end Controlled
end Holant.Channel.Filtration