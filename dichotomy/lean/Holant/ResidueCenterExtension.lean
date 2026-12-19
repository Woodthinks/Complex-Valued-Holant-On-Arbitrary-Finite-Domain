import Holant.ResidueCenterOrbit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A single finite extension degree suffices for the recorded transport
algebras on every active space of bounded dimension. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical

variable {X Y Z K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  {F : Matrix (X × Y) Z K} {G : Matrix Z (X × Y) K}
  {T : Matrix X X K} {Q : Matrix (X × X) (X × X) K}

omit [Fintype Z] in
theorem trace_pieces_of_projection (h : Projection (Supported F 1) Q) {m : ℕ}
    (hm : Fintype.card X ^ 2 ≤ m) (hdeg : m.factorial ∣ Module.finrank K L)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : L) ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (U : ∀ i, Fin (d i) → Fin (d i) → Matrix X X L) (b : Fin n → ℕ),
      (∀ i, NeZero (d i)) ∧ Pieces U b ∧
      Space (Pieces.entries U) = (transportAlgebra (F.map (algebraMap K L))).toSubmodule ∧
      Pieces.normalized U b = Q.map (algebraMap K L) := by
  let Ω := AlgebraicClosure K
  let θ : L →ₐ[K] Ω := IsAlgClosed.lift
  have hΩ := h.base_change (L := Ω)
  rw [Matrix.map_one (algebraMap K Ω) (map_zero _) (map_one _)] at hΩ
  obtain ⟨n,d,hn,⟨e⟩⟩ := (transport_trace hΩ).blocks
  let pivot (i : Fin n) : Fin (d i) := ⟨0,Nat.pos_of_ne_zero (hn i).out⟩
  let _ (i : Fin n) : Nonempty (Fin (d i)) := ⟨pivot i⟩
  let diag : (Fin n → Ω) →ₗ[Ω] (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) Ω) :=
    LinearMap.pi (fun i => (Matrix.scalarAlgHom (Fin (d i)) Ω).toLinearMap.comp (LinearMap.proj i))
  have hi : Function.Injective diag := by
    intro x y hxy
    funext i
    have hu := congrArg
      (fun z : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) Ω => z i (pivot i) (pivot i)) hxy
    change (Matrix.scalar _ (x i)) (pivot i) (pivot i) = (Matrix.scalar _ (y i)) (pivot i) (pivot i) at hu
    simpa only [Matrix.scalar_apply,Matrix.diagonal_apply_eq] using hu
  let g := (transportAlgebra (F.map (algebraMap K Ω))).val.toLinearMap.comp (e.symm.toLinearMap.comp diag)
  have hn' := LinearMap.finrank_le_finrank_of_injective (f := g)
    (Subtype.val_injective.comp (e.symm.injective.comp hi))
  have hf : Fintype.card (Fin n) ≤ m := by
    have hs : Fintype.card (Fin n) ≤ Fintype.card X ^ 2 := by
      simpa only [Module.finrank_fintype_fun_eq_card,Module.finrank_matrix,Module.finrank_self,mul_one,pow_two]
        using hn'
    exact hs.trans hm
  obtain ⟨E,hE⟩ := descend_idempotents θ F hf hdeg e
  have hL := h.base_change (L := L)
  rw [Matrix.map_one (algebraMap K L) (map_zero _) (map_one _)] at hL
  let : IsSemisimpleRing (transportAlgebra (F.map (algebraMap K L))) :=
    (transport_trace hL).semisimple
  have hs := center_fixed_of_projected_idempotents h θ e E hE
  obtain ⟨n,d,hd,⟨q⟩⟩ := semisimple_blocks_of_center hs
  let a (i : Fin n) : Fin (d i) := ⟨0,Nat.pos_of_ne_zero (hd i).out⟩
  obtain ⟨U,b,hU,hS⟩ := pieces_of_split q.symm a hchar
  refine ⟨n,d,U,b,hd,hU,hS,?_⟩
  have hQ := hU.projected
  rw [hS] at hQ
  exact Projection.unique hQ hL

theorem Record.trace_pieces_in_extension (h : Record F G T 1 Q) {m : ℕ}
    (hm : Fintype.card X ^ 2 ≤ m) (hdeg : m.factorial ∣ Module.finrank K L)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : L) ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (U : ∀ i, Fin (d i) → Fin (d i) → Matrix X X L) (b : Fin n → ℕ),
      (∀ i, NeZero (d i)) ∧ Pieces U b ∧
      Space (Pieces.entries U) = (transportAlgebra (F.map (algebraMap K L))).toSubmodule ∧
      Pieces.normalized U b = Q.map (algebraMap K L) :=
  trace_pieces_of_projection h.projected hm hdeg hchar

end Holant.Oracle.Chart.Transfer
