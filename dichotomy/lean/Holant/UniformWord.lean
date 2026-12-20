import Holant.UniformRows
import Holant.UniformGraphLength
import Holant.UniformField
import Holant.UniformReduction

/-! A word consists of field arithmetic, incidences and the dense
vertex rows. Only degrees refer to the fixed alphabet. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Encoding

variable {D : Type} [Fintype D] {k : ℕ}
  {X : Type} {K : X → Type} [∀ x, Field (K x)]
  (G : X → Instance (shape D k)) (e : Index K)
  (t : ∀ x, Physical.Input (K x) D (ports (G x)))

def word (x : X) : Word :=
  push (fieldWord e x) (push (input (G x)) (rowWord G e t x))

def answerWord (x : X) : Word :=
  unary (e.slot x (Packed.contract (Physical.pack (Many.ends (G x)) (t x)))).val

def size (x : X) := (G x).vertices + e.length x

private theorem join_cost {a b : X → Word} {n : X → ℕ}
    (ha : PolyCost n (fun x => (a x).length)) (hb : PolyCost n (fun x => (b x).length)) :
    PolyCost n (fun x => (push (a x) (b x)).length) := by
  simp only [push_length]
  exact (((PolyCost.const n 2).mul ha).add (.const n 1)).add hb

theorem word_size : PolyCost (size G e) (fun x => (word G e t x).length) := by
  have len : PolyCost (size G e) e.length :=
    (PolyCost.identity (size G e)).smaller (fun _ => Nat.le_add_left _ _)
  have vertices : PolyCost (size G e) (fun x => (G x).vertices) :=
    (PolyCost.identity (size G e)).smaller (fun _ => Nat.le_add_right _ _)
  exact join_cost (len.trans (fieldWord_poly e))
    (join_cost (vertices.trans (shape_input_poly G)) (rowWord_cost G e t))

variable [DecidableEq D] [Nonempty D] [∀ x,Fintype (K x)] [∀ x, DecidableEq (K x)]
    {N : ℕ} (p : X → ℕ) [∀ x,Fact (p x).Prime] [∀ x, CharP (K x) (p x)]

theorem compute (prog : Program (model D k) N) (hv : ∀ x, 0 < (G x).vertices)
    (hl : ∀ x, N < p x) (ht : ∀ x, Admissible (G x) (p x) (t x)) :
    Computes (word G e t) (answerWord G e t) := by
  let ρ := fun x => special D k (K x)
  let i := Classical.choice ‹Nonempty D›
  have all : Computes (word G e t) (fun x =>
      push (fieldWord e x) (push (input (G x)) (rowWord G e t x))) :=
    Builds.identity _
  have hg := all.snd.fst
  have ops := fieldAccess e all.fst
  have hp : Counts (word G e t) p := characteristic_counts e ops (fun x => Fact.out)
  exact prog _ G p K ρ e i t hg hp
    (rowAccess (model D k) G ρ e i t hg ops all.snd.snd) hv hl ht

/-- The clock counts the vertices and field elements. -/
theorem family_machine (prog : Program (model D k) N) (hv : ∀ x, 0 < (G x).vertices)
    (hl : ∀ x, N < p x) (ht : ∀ x, Admissible (G x) (p x) (t x)) :
    ∃ (A : Machine false) (P : Bound), ∀ x, A.Within blank (word G e t x) []
      (answerWord G e t x) (P.eval (size G e x)) := by
  obtain ⟨A,B,run⟩ := (compute G e t p prog hv hl ht).inFP
  obtain ⟨C,len⟩ := word_size G e t
  refine ⟨A,B.after C,fun x => ?_⟩
  obtain ⟨u,le,h⟩ := run x
  exact ⟨u,le.trans (B.le_after_of_le C (len x)),h⟩

end Holant.Oracle.Modular.UniformResidue
