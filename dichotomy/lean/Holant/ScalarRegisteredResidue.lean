import Holant.QuadraticFrame
import Holant.ClassicalRelations

/-! The numerical line test has the integral expectation as a lift.
The product proof is local in the vertices, before any line variable
is eliminated. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Quadratic.Model

variable {O G B K : Type} [CommRing O] [Field K] [AddCommGroup G] [AddCommGroup B]
  [Fintype G] [Fintype B] (M : Model O G B)

theorem readLine_reduce [DecidableEq K] (ρ : O →+* K) (hB : (Fintype.card B : K) ≠ 0)
    (views : List G) (full : ∀ x, x ∈ views) (a : G) (b : B) :
    (M.reduced ρ hB).readLine (ρ ∘ M.ket) a b views = ρ (M.line a b) := by
  have hn : (∑ x, (ρ ∘ M.dual) x * (ρ ∘ M.ket) x) = 1 := by
    rw [← map_one ρ,← M.normalization]
    simp only [map_sum,map_mul,Function.comp_apply]
  rw [Characters.readLine_correct _ _ _ _ _ hn _ full (M.reduced_eigenlines ρ hB),
    M.reduced_line]

end Holant.Quadratic.Model

namespace Holant.Quadratic.Mixed
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D B : Fin n → Type} {O K : Type} [CommRing O] [Field K]
  [∀ e, AddCommGroup (D e)] [∀ e, AddCommGroup (B e)]
  [∀ e, Fintype (D e)] [∀ e, Fintype (B e)] [∀ e, DecidableEq (D e)]
  (M : ∀ a, Model O (State p D a) (State p B a))

def liftedLine (s : Label D B) : O :=
  ∏ a, (M a).line (shift p s a) (frequency p s a)

omit [∀ e, DecidableEq (D e)] in
theorem lineEntry_lift (ρ : O →+* K) (hB : ∀ a, (Fintype.card (State p B a) : K) ≠ 0)
    (views : ∀ a, List (State p D a)) (full : ∀ a x, x ∈ views a) (s : Label D B) :
    lineEntry p (fun a => (M a).reduced ρ (hB a)) (fun a => ρ ∘ (M a).ket) views s =
      ρ (liftedLine p M s) := by
  rw [lineEntry,liftedLine,map_prod]
  exact Finset.prod_congr rfl fun a _ => (M a).readLine_reduce ρ (hB a)
    (views a) (full a) (shift p s a) (frequency p s a)

end Holant.Quadratic.Mixed

namespace Holant.Quadratic.Mixed.Frame
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {L K : Type} [Field K] [DecidableEq K] {d b : ℕ} (F : Frame L K d b)

theorem line_nonzero (l : L) : F.line l ≠ 0 ↔
    ∃ z, F.decode l = some z ∧ ∀ a,
      (F.C a).readLine (F.ket a) (shift F.p z a) (frequency F.p z a) (F.views a) ≠ 0 := by
  cases e : F.decode l with
  | none => simp [line,e]
  | some z =>
    simp only [line,e,Mixed.lineEntry,Finset.prod_ne_zero_iff]
    constructor
    · exact fun h => ⟨z,rfl,fun a => h a (Finset.mem_univ _)⟩
    · rintro ⟨y,hy,h⟩ a _
      obtain rfl := Option.some.inj hy
      exact h a

end Holant.Quadratic.Mixed.Frame

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort

variable {σ I V O K : Type} {D : σ → Type} [∀ t, Fintype (D t)] [Fintype I] [Fintype V]
  [CommRing O] [Field K] {s : I → σ} (C : Family D) (φ : O →+* ℂ) (ρ : O →+* K)

theorem residue_prod (f : V → Tuple D s → K) (h : ∀ v, C.residue φ ρ s (f v)) :
    C.residue φ ρ s (fun x => ∏ v, f v x) := by
  choose g hg he using h
  have hi (t : Finset V) : (C.integral φ).has s (fun x => ∏ v ∈ t, g v x) := by
    induction t using Finset.induction_on with
    | empty => simpa using (C.integral φ).one s
    | insert v t hv ht =>
      simp only [Finset.prod_insert hv]
      exact (C.integral φ).mul (hg v) ht
  refine ⟨_,hi Finset.univ,?_⟩
  funext x
  simp only [he,Function.comp_apply,map_prod]

end Holant.ClassicalSum.Family
