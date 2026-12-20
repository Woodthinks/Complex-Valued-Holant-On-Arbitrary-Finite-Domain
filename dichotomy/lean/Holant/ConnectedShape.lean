import Holant.ConnectedShapeBlock
import Holant.ManyPort

/-! A pair of copies of one spot on the left factor sees only that
factor. All contractions on the other colours contribute one scalar. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed

variable {C A B D : Type} [DecidableEq C] [DecidableEq A]

namespace CutShape

def spots (D : Type) (i : A × Bool) : Placement A D (D × D) :=
  (spot D i).pair (spot D i)

def spotPort (D : Type) (e : C ≃ A ⊕ B) (i : A × Bool) (a : A) :
    (spot D (left e i.1,i.2)).bundle.port (left e a) ≃
      (spot D i).bundle.port a where
  toFun p := ⟨p.val,Sum.inl.inj (e.symm.injective p.property)⟩
  invFun p := ⟨p.val,congrArg (left e) p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def spotMatch (D : Type) (e : C ≃ A ⊕ B) (i : A × Bool) :
    Bundle.Match (part (left e) (spots D (left e i.1,i.2)).bundle) (spots D i).bundle :=
  fun a => Equiv.sumCongr (spotPort D e i a) (spotPort D e i a)

theorem encode_left (e : C ≃ A ⊕ B) (i : A × Bool) (M : Channel.Op (D × D))
    (x y : State (spots D (left e i.1,i.2)).bundle D) :
    (spots D (left e i.1,i.2)).encode M x y =
      (spots D i).encode M
        ((Bundle.pull (spotMatch D e i)).symm (split e _ D x).1)
        ((Bundle.pull (spotMatch D e i)).symm (split e _ D y).1) := rfl

end CutShape

open CutShape

variable [Fintype C] [Fintype A] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Nonempty D]

theorem cut_shape_left (e : C ≃ A ⊕ B) (U : Op A D) (V : Op B D)
    (i : A × Bool) {M : Channel.Op (D × D)}
    (h : let P := spot D (e.symm (.inl i.1),i.2)
         Shape (start (cutTensor e U V)) (P.pair P).bundle ((P.pair P).encode M)) :
    ((spot D i).pair (spot D i)).Allows (start U) M := by
  let P := spots D (left e i.1,i.2)
  let Q := spots D i
  change Shape (start (cutTensor e U V)) P.bundle (P.encode M) at h
  obtain ⟨W,hW,E,J,hJ⟩ := block_of_shape _ h
  let f := spotMatch D e i
  let s := CutShape.split e P.bundle D
  let p := Bundle.pull (D := D) f
  let r : State (part (right e) P.bundle) D := fun _ _ => Classical.arbitrary D
  let G := (restrict (left e) J).value (padded U)
  let z := (restrict (right e) J).value (padded V) r r
  have eq : z • Bundle.relabel f f G = Q.encode M := by
    ext x y
    have t := value_cut e U V J (s.symm (p x,r)) (s.symm (p y,r))
    rw [hJ,encode_left e i M] at t
    simp only [s,p,f,P,Equiv.apply_symm_apply,Equiv.symm_apply_apply] at t
    exact (mul_comm _ _).trans t.symm
  change OpenCone (start U) Q.bundle (Q.encode M)
  rw [← eq]
  exact ((shape_of_block U (restrict (left e) J)).relabel f f).openCone.smul z

end Holant.Many
