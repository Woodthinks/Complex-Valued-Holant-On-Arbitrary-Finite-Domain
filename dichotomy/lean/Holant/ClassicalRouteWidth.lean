import Holant.ClassicalRouteRigid

/-!
# Uniform bound on the number of reachable keys

Comparisons may use different registers for different pairs. Actual
maps normalized by their output support give the same canonical line
throughout. Thus a list of pairwise distinct nonzero maps, each pair
appearing in one physical family, has length at most d^4.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U V : Placement α D X} {A B : Map X X}

theorem Both.separate (H : Physical S) (h : Both S U V A B) :
    line (vector A) = line (vector B) ∨ line (vector A) * line (vector B) = 0 := by
  obtain ⟨T,I,_,_,_,_,P,E,F,hk,hg,i,j,rfl,rfl⟩ := h
  exact support_test H hk.sectors (fun t => Matrix.posSemidef_vecMulVec_self_star _)
    (vectorize H hk hg) i j

theorem Both.orth (H : Physical S) (h : Both S U V A B) (a : Normalized A) (b : Normalized B)
    (ha : A ≠ 0) (hb : B ≠ 0) (ht : A ≠ B) :
    line (vector A) * line (vector B) = 0 := by
  refine (Both.separate H h).resolve_left ?_
  intro he
  obtain ⟨c,hc⟩ := (line_image (vector B) (vector A)).mp (by
    rw [← he]
    exact ⟨vector A,line_fixes _⟩)
  exact ht (scalar_unique a b c ha hb (vector_injective hc))

theorem dot_orth {Y : Type} [Fintype Y] [DecidableEq Y] {v w : Y → ℂ}
    (h : line v * line w = 0) : star v ⬝ᵥ w = 0 := by
  have he : star v ᵥ* line v = star v := by
    simpa only [Matrix.star_mulVec,(line_pos v).isHermitian.eq]
      using congrArg star (line_fixes v)
  calc
    star v ⬝ᵥ w = (star v ᵥ* line v) ⬝ᵥ (line w *ᵥ w) := by rw [he,line_fixes]
    _ = 0 := by rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,h,Matrix.vecMul_zero,
        zero_dotProduct]

theorem Both.inner (H : Physical S) (h : Both S U V A B) (a : Normalized A) (b : Normalized B)
    (ha : A ≠ 0) (hb : B ≠ 0) (ht : A ≠ B) :
    (Aᴴ * B).trace = 0 := by
  have he := dot_orth (Both.orth H h a b ha hb ht)
  rw [← he,Matrix.trace,dotProduct]
  let v := fun p : (X × X) × (X × X) => star (A p.2 p.1) * B p.2 p.1
  calc
    _ = ∑ p, v p := by
      rw [Fintype.sum_prod_type v]
      rfl
    _ = _ := Fintype.sum_equiv (Mixing.weave X X X X) _ _ fun _ => rfl

theorem width {I : Type} [Fintype I] (H : Physical S) {f : I → Map X X}
    (hc : ∀ i j, i ≠ j → Both S U V (f i) (f j)) (he : Function.Injective f)
    (hn : ∀ i, f i ≠ 0) (hs : ∀ i, Normalized (f i)) :
    Fintype.card I ≤ Fintype.card X ^ 4 := by
  have h : Sectors (fun i => line (vector (f i))) :=
    ⟨fun _ => (line_pos _).isHermitian.eq,fun _ => line_idem _,
      fun i j hij => Both.orth H (hc i j hij) (hs i) (hs j) (hn i) (hn j) (he.ne hij),
      fun i => mt (line_zero _).mp (mt (vector_zero _).mp (hn i))⟩
  simpa only [Fintype.card_prod,show ∀ d : ℕ, d * d * (d * d) = d ^ 4 from fun d => by ring]
    using h.bound

end Route

end Holant.Pauli

