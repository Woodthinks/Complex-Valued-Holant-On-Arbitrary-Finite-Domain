import Holant.MachineFitLift

/-!
# Stacking a trace projection

The dual positions are placed in the column bundle. This permutation
of entries implements the projection on vectorized operators and
keeps all calculations bilinear. The second push test depends only
on the range of this matrix, even when it is singular.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart

open Matrix
open scoped Kronecker
variable {k X Y A B : Type} [Field k] [Fintype X] [Fintype Y]

namespace Stack
abbrev Doubled (X Y : Type) := (X × X) × (Y × Y)

def pair : Doubled X Y ≃ (X × Y) × (X × Y) :=
  ⟨fun p => ((p.1.1,p.2.1),p.1.2,p.2.2),fun p => ((p.1.1,p.2.1),p.1.2,p.2.2),
   fun _ => rfl,fun _ => rfl⟩

def vector (D : Matrix (X × Y) (X × Y) k) : Doubled X Y → k :=
  fun t => D (pair t).1 (pair t).2

def table (v : Doubled X Y → k) : Matrix (X × Y) (X × Y) k :=
  Matrix.of fun a b => v (pair.symm (a,b))

def stack (Q : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) k) :
    Matrix (Doubled X Y) (Doubled X Y) k :=
  Matrix.of fun s t => Q ((pair s).1,(pair t).2) ((pair s).2,(pair t).1)

variable {Q : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) k}

omit [Fintype X] [Fintype Y] [Field k] in
theorem vector_injective : Function.Injective (vector (X := X) (Y := Y) (k := k)) :=
  fun _ _ h => congrArg table h

theorem apply (D : Matrix (X × Y) (X × Y) k) :
    stack Q *ᵥ vector D = vector (readPair Q D) := by
  funext t
  change (∑ p, Q ((pair t).1,(pair p).2) ((pair t).2,(pair p).1) * D (pair p).1 (pair p).2) =
    ∑ i, ∑ j, Q ((pair t).1,i) ((pair t).2,j) * D j i
  rw [Finset.sum_comm,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv pair _ _ fun _ => rfl

theorem range {S : Matrix (X × Y) (X × Y) k → Prop}
    (h : Projection S Q) (D : Matrix (X × Y) (X × Y) k) :
    vector D ∈ LinearMap.range (stack Q).mulVecLin ↔ S D := by
  constructor
  · rintro ⟨v,hv⟩
    change stack Q *ᵥ vector (table v) = vector D at hv
    rw [apply] at hv
    exact ((h _ _).mpr (vector_injective hv.symm)).1
  · intro hd
    have e := (h D D).mp ⟨hd,fun _ _ => rfl⟩
    exact ⟨vector D,by rw [Matrix.mulVecLin_apply,apply,← e]⟩

omit [Fintype X] [Fintype Y] in
theorem map {r : Type} [Field r] (f : k →+* r) : (stack Q).map f = stack (Q.map f) := rfl

omit [Fintype X] [Fintype Y] in
theorem readable {T : Type} {K : T → Type} {enc : T → Word} {e : Index K}
    {U : ∀ t, Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) (K t)}
    [∀ t, Field (K t)] (h : MatRead enc e U) :
    MatRead enc e (fun t => stack (U t)) :=
  fun s t => h ((pair s).1,(pair t).2) ((pair s).2,(pair t).1)

end Stack

namespace Pushed
variable [DecidableEq X] [DecidableEq Y] [Fintype A] [Fintype B]
  {F : Matrix (X × Y) A k} {G : Matrix (X × Y) B k} {D : Matrix X X k}

theorem restrict (h : Pushed F D) (le : LinearMap.range G.mulVecLin ≤ LinearMap.range F.mulVecLin) :
    Pushed G D := by
  obtain ⟨E,e⟩ := h
  refine ⟨E,Matrix.mulVec_injective (funext fun v => ?_)⟩
  obtain ⟨w,hw⟩ := le (show G *ᵥ v ∈ LinearMap.range G.mulVecLin from ⟨v,rfl⟩)
  change F *ᵥ w = G *ᵥ v at hw
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← hw,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,e]

theorem same (e : LinearMap.range F.mulVecLin = LinearMap.range G.mulVecLin) :
    Pushed F D ↔ Pushed G D :=
  ⟨fun h => h.restrict e.ge,fun h => h.restrict e.le⟩

end Pushed
end Holant.Oracle.Chart
