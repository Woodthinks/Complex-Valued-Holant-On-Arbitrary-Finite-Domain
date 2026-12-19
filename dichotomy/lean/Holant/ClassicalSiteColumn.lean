import Holant.ClassicalSiteSelection

/-!
# Column coordinates for a coherent profile

Columns consist of a classical label and one letter in every virtual
position. The bilinear bond is the exact indicator of equality of
these data, including on self-loops.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites.Profile

open Conditional Replay Slot Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} (W : N.Profile p)

abbrev Index := Σ j, Config (W.L.T j)
def column : Matrix (B p) W.Index ℂ := Matrix.of fun x a => W.L.V a.1 x a.2

theorem projection : W.column * W.columnᴴ = N.active p := by
  rw [← W.panel.total]
  ext x y
  rw [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← W.L.supp j,Matrix.mul_apply]
  rfl

theorem included (j : W.J) : W.E j * W.L.V j = W.L.V j := by
  rw [← W.L.supp,Matrix.mul_assoc,W.L.iso,Matrix.mul_one]

theorem orth {j k : W.J} (hj : j ≠ k) : (W.L.V j)ᴴ * W.L.V k = 0 := by
  have he := congrArg Matrix.conjTranspose (W.included j)
  rw [Matrix.conjTranspose_mul,W.panel.sectors.adj] at he
  rw [← he,← W.included k,Matrix.mul_assoc,← Matrix.mul_assoc (W.E j),
    W.panel.sectors.orth _ _ hj,Matrix.zero_mul,Matrix.mul_zero]

theorem isometry : W.columnᴴ * W.column = 1 := by
  ext ⟨j,x⟩ ⟨k,y⟩
  change ((W.L.V j)ᴴ * W.L.V k) x y = _
  by_cases he : j = k
  · subst k
    rw [W.L.iso]
    simp [Matrix.one_apply]
  rw [W.orth he]
  simp [he]

theorem dual {t : N.Sources} (W : N.Profile t.val) (T : N.Profile (N.σ t.val))
    (he : T = W.reverse (t := t)) (a : W.Index) (b : T.Index) :
    (∑ x, W.column x a * T.column (N.e t.val x) b) =
      if HEq a.1 b.1 ∧ HEq a.2 b.2 then 1 else 0 := by
  subst T
  change W.Index at b
  have hf (x : B t.val) :
      (W.reverse (t := t)).column (N.e t.val x) b = star (W.column x b) :=
    reverse_entry (N.e t.val) (W.L.V b.1) x b.2
  have hg : (∑ x, W.column x a * (W.reverse (t := t)).column (N.e t.val x) b) =
      (W.columnᴴ * W.column) b a := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [hf,Matrix.conjTranspose_apply,mul_comm]
  rw [hg,W.isometry,Matrix.one_apply]
  change (if b = a then (1 : ℂ) else 0) = (if HEq a.1 b.1 ∧ HEq a.2 b.2 then 1 else 0)
  exact if_congr (eq_comm.trans (Sigma.ext_iff.trans (by simp))) rfl rfl

end Sites.Profile

end Holant.Pauli

