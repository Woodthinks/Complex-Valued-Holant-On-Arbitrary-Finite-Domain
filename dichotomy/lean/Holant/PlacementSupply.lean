import Holant.PlacementCone
import Holant.CookFlip
import Holant.CookDouble

/-! A single joint evaluator realizes a list of matrices on any ordered
boundary, even when different ports have different variances. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Rank Oracle Channel Matrix
variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
variable {A B : Bundle C} {S : Set (Gate A D)} {ε : Bool} {ok : Answer → Prop}

theorem FiniteSupply.relabel (s : FiniteSupply ε ok S) (f g : Match A B) :
    FiniteSupply ε ok (Bundle.relabel f g '' S) := by
  apply (s.blocks (B := B) (E := void C) (W := Unit)).restrict
  rintro _ ⟨M,hm,rfl⟩
  let k (p : Match A B) (c : C) :=
    ((Equiv.uniqueProd (A.port c) Unit).trans (p c)).trans (Equiv.emptySum Empty _).symm
  let J : Block A B (void C) Unit (Gate A D) := ⟨fun _ => M,k f,k g⟩
  refine ⟨J,fun _ => hm,?_⟩
  let : Unique (State (void C) D) :=
    ⟨⟨fun _ p => nomatch p⟩,fun _ => by funext c p; nomatch p⟩
  ext x y
  rw [Block.value,Matrix.of_apply,Fintype.sum_unique,Fintype.prod_unique]
  rfl

namespace Placement

variable (P : Placement C D X)

def ports := signedBundle P.bundle P.sign

def coordinates : State P.ports D ≃ X :=
  (ungroup P.bundle P.sign D).trans P.basis

variable [DecidableEq D] [Fintype X] [DecidableEq X] [Nonempty D]

theorem supply (s : FiniteSupply ε ok S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c)) :
    Offers ε ok P.coordinates.symm (P.raw S) := by
  apply ((s.insert_one (B := P.bundle) one inh).reversePorts P.sign).restrict
  rintro _ ⟨_,⟨M,hm,rfl⟩,rfl⟩
  refine ⟨M,hm,?_⟩
  ext x y
  change signedGate P.bundle P.sign M x y = P.decode M (P.coordinates x) (P.coordinates y)
  change _ = reversePorts P.sign M (P.basis.symm (P.basis (ungroup P.bundle P.sign D x)))
    (P.basis.symm (P.basis (ungroup P.bundle P.sign D y)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem source (s : FiniteSupply ε ok S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (h : Common S) :
    Source (Offers ε ok P.coordinates.symm) (P.ordinary S) :=
  source_of_offers (P.supply s one inh) (P.raw_one S) (P.raw_common S h)

end Placement
end Holant.Cook.Directed
