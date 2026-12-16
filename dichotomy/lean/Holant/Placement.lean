import Holant.CookSigned
import Holant.ShapeSite
import Holant.CookIdentity
import Holant.ChannelTag

/-!
# Oriented boundaries

A placement assigns an ordered matrix state type to physical ports,
each with a variance. Matrix multiplication joins equal logical ports.
A reversed port interchanges the two physical directions of that join.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Channel Matrix
open scoped Kronecker
variable {C D X Y Z : Type} {A : Bundle C}

structure Placement (C D X : Type) where
  bundle : Bundle C
  sign : ∀ c, bundle.port c → Bool
  basis : State bundle D ≃ X

namespace Placement
variable (P : Placement C D X) (Q : Placement C D Y)

def encode (M : Op X) : Gate P.bundle D :=
  reversePorts P.sign (M.submatrix P.basis P.basis)

def decode (N : Gate P.bundle D) : Op X :=
  (reversePorts P.sign N).submatrix P.basis.symm P.basis.symm

theorem encode_decode (N : Gate P.bundle D) : P.encode (P.decode N) = N := by
  rw [encode,decode,Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self,Matrix.submatrix_id_id,reverse_twice]

theorem decode_encode (M : Op X) : P.decode (P.encode M) = M := by
  rw [decode,encode,reverse_twice,Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm,Matrix.submatrix_id_id]

def pair : Placement C D (X × Y) where
  bundle := P.bundle.join Q.bundle
  sign c := Sum.elim (P.sign c) (Q.sign c)
  basis := (separate _ _ _).trans (P.basis.prodCongr Q.basis)

theorem encode_pair (M : Op X) (N : Op Y) :
    (P.pair Q).encode (M ⊗ₖ N) = together (P.encode M) (Q.encode N) := by
  ext x y
  rfl

theorem encode_adj (M : Op X) : P.encode Mᴴ = (P.encode M)ᴴ := rfl

variable [Fintype C] [DecidableEq C] [Fintype D]

theorem encode_left [Fintype Y] (M : Op (X × Y)) :
    P.encode (Channel.left M) = close Q.bundle ((P.pair Q).encode M) := by
  ext x y
  change (∑ z : Y, M (P.basis (flip P.sign x y),z) (P.basis (flip P.sign y x),z)) =
    ∑ z : State Q.bundle D, _
  symm
  apply Fintype.sum_equiv Q.basis _ _
  intro z
  have h (x y : State P.bundle D) :
      (P.pair Q).basis (flip (P.pair Q).sign (merge x z) (merge y z)) =
        (P.basis (flip P.sign x y),Q.basis z) := by
    change (P.basis _,Q.basis (fun c i => if Q.sign c i then z c i else z c i)) = _
    simp only [ite_self]
    rfl
  change M ((P.pair Q).basis (flip (P.pair Q).sign (merge x z) (merge y z)))
    ((P.pair Q).basis (flip (P.pair Q).sign (merge y z) (merge x z))) = _
  rw [h,h]

omit [Fintype D] [DecidableEq C] in
theorem encode_one [DecidableEq X] [DecidableEq D] : P.encode 1 = 1 := by
  have h (x y : State P.bundle D) : flip P.sign x y = flip P.sign y x ↔ x = y := by
    constructor
    · intro e
      funext c p
      have u := congrFun (congrFun e c) p
      cases t : P.sign c p
      · simpa [flip,t] using u
      · simpa [flip,t] using u.symm
    · rintro rfl
      rfl
  ext x y
  simp [encode,reversePorts,Matrix.one_apply,h]

def Allows (S : Set (Gate A D)) (M : Op X) := OpenCone S P.bundle (P.encode M)

variable {P Q} {S : Set (Gate A D)} {M : Op X} {N : Op Y}

theorem Allows.pair (h : P.Allows S M) (g : Q.Allows S N) :
    (P.pair Q).Allows S (M ⊗ₖ N) := by
  rw [Allows,encode_pair]
  exact OpenCone.together h g

theorem Allows.adjoint (h : P.Allows S M) (g : ∀ T ∈ S, OpenCone S A Tᴴ) :
    P.Allows S Mᴴ := OpenCone.adjoint h g

theorem Allows.left [Fintype Y] {M : Op (X × Y)} (h : (P.pair Q).Allows S M) :
    P.Allows S (Channel.left M) := by
  rw [Allows,encode_left P Q]
  exact OpenCone.close h

theorem allows_one [DecidableEq X] [DecidableEq D] [Nonempty D]
    (one : 1 ∈ S) (h : ∀ c, Nonempty (A.port c)) : P.Allows S 1 := by
  obtain ⟨a,ha,h⟩ := realized_one P.bundle one h
  rw [Allows,encode_one]
  exact OpenCone.of_scaled h ha

end Placement
end Holant.Cook.Directed
