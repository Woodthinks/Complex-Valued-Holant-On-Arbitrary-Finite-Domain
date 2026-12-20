import Holant.ConnectedEquationPacked
import Holant.ConnectedFinite

/-! Integer equations for the whole-base test on a fixed incidence
pattern. Tables may vary independently at the vertices or be shared by
the vertices bearing a common label. Both descriptions work over all
complex entries and do not require connectivity. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Interpolation _root_.Holant.Directed

variable {D : Type} {F : Alphabet D} (H : Instance F)

/-- The coordinates with a separate table at each vertex. -/
abbrev VertexCoordinates := (v : Fin H.vertices) × (Fin (F.degree (H.graph.label v)) → D)

def vertexNetwork (x : VertexCoordinates H → ℂ) : Op (Color H) D :=
  Matrix.of fun a b => ∏ v, x ⟨v,fun i =>
    let p := ends H ⟨v,i⟩
    if p.2 then b p.1 else a p.1⟩

private theorem vertex_regular (a b : Color H → D) :
    Regular (fun x => vertexNetwork H x a b) := by
  simp only [vertexNetwork,Matrix.of_apply]
  apply Regular.prod
  intro v
  exact Regular.var _

variable [Fintype D] [DecidableEq D] [Nonempty D]

theorem vertex_hull :
    hull {x | PackedMatched (vertexNetwork H x)} = {x | PackedMatched (vertexNetwork H x)} :=
  packedMatched_hull (vertexNetwork H) (vertex_regular H)

theorem vertex_integer_equations :
    ∃ L : Finset (MvPolynomial (VertexCoordinates H) ℤ), ∀ x,
      PackedMatched (vertexNetwork H x) ↔
        ∀ p ∈ L, MvPolynomial.eval₂ (algebraMap ℤ ℂ) x p = 0 := by
  apply packed_integer_equations (vertexNetwork H) (vertex_regular H)
  intro σ x
  ext
  simp only [vertexNetwork,Matrix.map_apply,Matrix.of_apply,map_prod,Function.comp_apply]

/-- Shared alphabet entries with the prescribed identity at bare wires. -/
def formatNetwork (x : FormatCoordinates F → ℂ) : Op (Color H) D :=
  vertexNetwork H (fun u => formatWeight F x (H.graph.label u.1) u.2)

omit [Fintype D] [Nonempty D] in
private theorem weight_regular (i : F.Label) (a : Fin (F.degree i) → D) :
    Regular (fun x => formatWeight F x i a) := by
  cases i
  · exact Regular.const _
  · exact Regular.var _

omit [Fintype D] [Nonempty D] in
private theorem format_regular (a b : Color H → D) :
    Regular (fun x => formatNetwork H x a b) := by
  simp only [formatNetwork,vertexNetwork,Matrix.of_apply]
  apply Regular.prod
  intro v
  exact weight_regular _ _

omit [Fintype D] [Nonempty D] in
private theorem weight_map (σ : ℂ ≃+* ℂ) (x : FormatCoordinates F → ℂ)
    (i : F.Label) (a : Fin (F.degree i) → D) :
    formatWeight F (σ ∘ x) i a = σ (formatWeight F x i a) := by
  cases i
  · simp [formatWeight,apply_ite σ]
  · rfl

theorem connected_hull :
    hull {x | PackedMatched (formatNetwork H x)} = {x | PackedMatched (formatNetwork H x)} :=
  packedMatched_hull (formatNetwork H) (format_regular H)

/-- The normalized positive criterion on a fixed graph is the simultaneous
vanishing of finitely many integer polynomials in the alphabet entries. -/
theorem connected_integer_equations :
    ∃ L : Finset (MvPolynomial (FormatCoordinates F) ℤ), ∀ x,
      PackedMatched (formatNetwork H x) ↔
        ∀ p ∈ L, MvPolynomial.eval₂ (algebraMap ℤ ℂ) x p = 0 := by
  apply packed_integer_equations (formatNetwork H) (format_regular H)
  intro σ x
  ext
  simp only [formatNetwork,vertexNetwork,Matrix.map_apply,Matrix.of_apply,map_prod,weight_map]

section Transport
variable {I V E : Type} [Fintype V] {r s : I → ℕ}

private def entry (g : Wiring r V E Empty) (f : (i : I) → (Fin (r i) → D) → ℂ)
    (a b : E → D) : ℂ :=
  ∏ v, f (g.label v) fun i =>
    let p := (g.pin.trans (Equiv.sumEmpty _ _)) ⟨v,i⟩
    if p.2 then b p.1 else a p.1

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem entry_retype (eq : r = s) (g : Wiring r V E Empty)
    (f : (i : I) → (Fin (r i) → D) → ℂ) (k : (i : I) → (Fin (s i) → D) → ℂ)
    (e : ∀ i, HEq (f i) (k i)) (a b : E → D) :
    entry (eq ▸ g) k a b = entry g f a b := by
  subst s
  have h : f = k := funext fun i => eq_of_heq (e i)
  subst k
  rfl

end Transport

omit [Nonempty D] in
theorem network_refill (x : FormatCoordinates F → ℂ) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    network (refill F x hx H) = formatNetwork H x := by
  have e : F.degree = (withEntries F x hx).degree := by funext i; cases i <;> rfl
  ext a b
  rw [network_entry]
  exact entry_retype e H.graph (formatWeight F x) (withEntries F x hx).table
    (by intro i; cases i <;> rfl) a b

/-- On algebraic entries these are the tests of the original representative API. -/
theorem connected_integer_equations_refill :
    ∃ L : Finset (MvPolynomial (FormatCoordinates F) ℤ), ∀ (x : FormatCoordinates F → ℂ)
      (hx : ∀ i, IsAlgebraic ℚ (x i)),
      (∀ R : Representative (refill F x hx H), R.val ≠ 0 → R.Matched) ↔
        ∀ p ∈ L, MvPolynomial.eval₂ (algebraMap ℤ ℂ) x p = 0 := by
  obtain ⟨L,hL⟩ := connected_integer_equations H
  refine ⟨L,fun x hx => ?_⟩
  rw [← packedMatched_iff_representative,network_refill]
  exact hL x

end Holant.Many
