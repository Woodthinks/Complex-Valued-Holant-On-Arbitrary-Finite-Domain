import Holant.PassageFrames
import Holant.PassageLetters
import Holant.PassageLocal

/-! Each crossing in the weight transport is realized by the actual
two-incidence marginal. Paths may revisit vertices and edges. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset

open Passage Channel.Passage
attribute [local instance high] modeNorm modeSemi modeSpace
variable {pin} (he : ∀ p, N.e p = Equiv.refl D) (h : Aligned N.sides pin)
    {v : V} {i j : I v}

omit [Nonempty D] in
private theorem same {P Q T W : Placement C D D}
    (hp : Placement.Order P T (Equiv.refl D)) (hq : Placement.Order Q W (Equiv.refl D))
    {M : Op (D × D)} (ht : (T.pair W).Allows S M) :
    (P.pair Q).Allows S M := (hp.parallel hq).move ht

include he in
theorem crossing [DecidableEq D] (hij : i ≠ j) :
    Nonempty (Passage.Path (E := fun c => ↥(r.mode pin c)) (X := fibre (N := N) pin)
      (i := (pin ⟨v,i⟩).1) (j := (pin ⟨v,j⟩).1) S (r.wire pin) (r.transfer h hij)) := by
  obtain ⟨b,U,hu,hu',ep,eu,hs,hx⟩ := r.port_frame he h ⟨v,i⟩
  obtain ⟨a,F,hf,hf',eq,ef,ht,hy⟩ := r.port_frame he h ⟨v,j⟩
  let K := fun k => N.Kept ⟨v,k⟩
  let O := Change.Bundle.one K
  let f := N.rescaled r.c v
  have hd : Disjoint ({i} : Finset (I v)) {j} := by simpa using hij
  let Z := Change.slices (O i) (O j) hd rfl f
  have zc : choi Z = reduced f ((O i).pair (O j) hd rfl) := rfl
  have hl : sigma Z = reduced f (O i) := by
    rw [← left_eq,zc,reduced_left]
  have hr : sigma (adj Z) = (reduced f (O j))ᵀ := by
    rw [sigma,← right_choi,zc,reduced_right]
  have hv : Supported Z := ⟨by rw [hr]; exact ((r.L.spot v).full j).transpose,
    by rw [hl]; exact (r.L.spot v).full i⟩
  refine Passage.of_local b a hu hu' hf hf' eu ef ?_ hv
    (hl.trans hs) (hr.trans (congrArg Matrix.transpose ht)) ?_ ?_
  · have hc := (N.included v).scale (r.c v)
    have hh := hc.marginal ((Assembly.single (N.P v) i).pair
      (Assembly.single (N.P v) j) hd rfl)
      ((Along.single (N.maps v) hc.iso i).pair (Along.single (N.maps v) hc.iso j) hd rfl)
    apply same ep eq
    rw [zc]
    exact hh
  · intro x
    rw [← hy,← hx]
    exact read_push (V := Z) hv.target (r.transfer_eq h hij x) (by
      rw [hl]
      exact ((System.localChoice r.T v).within i (r.op_in h i _)).2.2)
  intro x
  rw [← hx,← hy,r.transfer_reverse h]
  have hz : choi (Channel.Passage.dual (adj Z)) = reduced f ((O j).pair (O i) hd.symm rfl) := by
    have e : ∀ (u : Finset (I v)) (hu : u = {j} ∪ {i}),
        reduced f ((O j).pair (O i) hd.symm hu) = reduced f ((O j).pair (O i) hd.symm rfl) :=
      fun u hu => by subst u; rfl
    rw [← e ({i} ∪ {j}) (Finset.union_comm _ _)]
    ext ⟨y,z⟩ ⟨y',z'⟩
    rw [turned,zc]
    exact reduced_map f _ _ Prod.swap (fun _ => rfl) _ _
  have hrv : (sigma (adj Z))ᵀ = reduced f (O j) := by
    rw [hr,Matrix.transpose_transpose]
  exact read_back (V := Z) (by rw [hrv]; exact (r.L.spot v).full j)
    (by rw [hz]; exact r.transfer_eq h hij.symm x) (by
      rw [hrv]
      exact ((System.localChoice r.T v).within j (r.op_in h j _)).2.2)

end Toral
end Holant.Pauli.Sites
