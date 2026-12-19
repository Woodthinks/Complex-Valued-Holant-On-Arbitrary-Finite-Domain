import Holant.ClassicalHistory
import Holant.ClassicalHilbertJoint

/-!
# Three simultaneous windows on a single controlled wire

Write the old group, the neighbour, and the observed position on
three fresh copies. All three operations are sector-wise exchanges.
The old wire is traced out only after the three transfers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Spread

open Mixing Change

variable {X A J : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype J]

def returnOld (X : Type) : X × (X × X) ≃ (X × X) × X :=
  (Equiv.prodAssoc X X X).symm.trans
    ((Equiv.prodComm X X).prodCongr (Equiv.refl X))

def middle (G : Op (X × X)) (E : Op X) (R : Op (X × X)) :=
  let T := G ⊗ₖ (1 : Op X)
  (T * join E R * T).submatrix (returnOld X) (returnOld X)

def triple (F G H : Op (X × X)) (E R : Op X) :=
  (carry F E (middle G E (H * (R ⊗ₖ E) * H))).submatrix
    (Equiv.prodAssoc X X X) (Equiv.prodAssoc X X X)

theorem middle_lift {U : Matrix X A ℂ} {F : Op (X × X)} {G : Op (A × A)}
    (h : F * (U ⊗ₖ U) = (U ⊗ₖ U) * G) (k : (U ⊗ₖ U)ᴴ * F = G * (U ⊗ₖ U)ᴴ)
    (E : Op A) (R : Op (A × A)) :
    middle F (expand U E) (expand (U ⊗ₖ U) R) =
      expand (U ⊗ₖ (U ⊗ₖ U)) (middle G E R) := by
  have h1 : (F ⊗ₖ (1 : Op X)) * ((U ⊗ₖ U) ⊗ₖ U) =
      ((U ⊗ₖ U) ⊗ₖ U) * (G ⊗ₖ (1 : Op A)) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.mul_one]
  have h2 : ((U ⊗ₖ U) ⊗ₖ U)ᴴ * (F ⊗ₖ (1 : Op X)) =
      (G ⊗ₖ (1 : Op A)) * ((U ⊗ₖ U) ⊗ₖ U)ᴴ := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      k,Matrix.one_mul,Matrix.mul_one]
  have he : ((U ⊗ₖ U) ⊗ₖ U).submatrix (returnOld X) (returnOld A) = U ⊗ₖ (U ⊗ₖ U) := by
    ext ⟨x,y,z⟩ ⟨a,b,c⟩
    change U y b * U x a * U z c = U x a * (U y b * U z c)
    ring
  unfold middle
  dsimp only
  rw [join_expand,sandwich h1 h2,reorder _ _ _ (returnOld A),he]

theorem triple_lift {E : J → Op X} (L : Grid E) (h : Conditional.Sectors E) (a : J)
    (r s t : Finset L.I) (R : Op (Config (L.T a))) :
    triple (L.gate r) (L.gate s) (L.gate t) (E a) (expand (L.V a) R) =
    expand ((L.V a ⊗ₖ L.V a) ⊗ₖ L.V a)
      (triple (flipGate (Slot.swap (L.T a) r)) (flipGate (Slot.swap (L.T a) s))
        (flipGate (Slot.swap (L.T a) t)) 1 R) := by
  have hr := Active.intertwine L h a r
  have hs := Active.intertwine L h a s
  have ht := Active.intertwine L h a t
  have he : E a = expand (L.V a) 1 := by rw [Channel.expand,Matrix.mul_one,L.supp]
  have hv : (L.V a ⊗ₖ (L.V a ⊗ₖ L.V a)).submatrix (Equiv.prodAssoc X X X)
      (Equiv.prodAssoc _ _ _) = ((L.V a ⊗ₖ L.V a) ⊗ₖ L.V a) := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
    exact (mul_assoc _ _ _).symm
  rw [triple,he,← expand_pair,sandwich ht.1 ht.2,middle_lift hs.1 hs.2,
    carry_lift _ (L.iso a) hr.1 hr.2,reorder _ _ _ (Equiv.prodAssoc _ _ _),hv]
  rfl

theorem triple_entry (p q r : Equiv.Perm (X × X)) (hp : p.symm = p)
    (hq : q.symm = q) (hr : r.symm = r) (R : Op X) (x y z u v w : X) :
    triple (flipGate p) (flipGate q) (flipGate r) 1 R ((x,y),z) ((u,v),w) =
    ∑ t, (1 : Op X) (p (x,t)).1 (p (u,t)).1 *
      ((1 : Op X) (q (y,(p (x,t)).2)).1 (q (v,(p (u,t)).2)).1 *
      (R (r ((q (y,(p (x,t)).2)).2,z)).1 (r ((q (v,(p (u,t)).2)).2,w)).1 *
       (1 : Op X) (r ((q (y,(p (x,t)).2)).2,z)).2 (r ((q (v,(p (u,t)).2)).2,w)).2)) := by
  change carry (flipGate p) 1 (middle (flipGate q) 1 (flipGate r * (R ⊗ₖ 1) * flipGate r))
    (x,y,z) (u,v,w) = _
  rw [carry_entry p hp]
  have hm (F : Op (X × X)) (a b : (X × X) × X) : join 1 F a b =
      (1 : Op X) a.1.1 b.1.1 * F (a.1.2,a.2) (b.1.2,b.2) := rfl
  simp only [middle,hm,Matrix.submatrix_apply,leave,flip_mul,mul_flip,Equiv.prodCongr_symm,hq,hr]
  rfl

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : Placement C D X} {k : History S}

theorem triple_gate (H : Physical S) {F M N : Op (X × X)} {E R : Op X}
    (hf : k.Has (P.pair P) F) (hm : k.Has (P.pair P) M) (hn : k.Has (P.pair P) N)
    (he : k.Has P E) (hr : k.Has P R) :
    k.Has ((P.pair P).pair P) (triple F M N E R) := by
  have h1 := (hn.mul (hr.pair H he)).mul hn
  have h2 := (he.pair H h1).move (Conditional.assoc P P P)
  have h3 := hm.pair H (k.one H P)
  have hg : k.Has (P.pair (P.pair P)) (middle M E (N * (R ⊗ₖ E) * N)) :=
    ((h3.mul h2).mul h3).move ((Conditional.assoc P P P).inverse.seq
      ((Conditional.swap P P).parallel (Conditional.same P)))
  have h4 := (he.pair H hg).move (Conditional.assoc P P (P.pair P))
  have h5 := hf.pair H (k.one H (P.pair P))
  exact ((((h5.mul h4).mul h5).move (move_across P (P.pair P) P)).left).move
    (Conditional.assoc P P P)

end Slot.Spread

end Holant.Pauli

