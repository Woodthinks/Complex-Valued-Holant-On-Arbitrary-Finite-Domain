import Holant.SealShapeBlock
import Holant.ManyWireRankStrata
import Holant.BouquetOrdinaryReverse
import Holant.ConnectedTransfer

/-! A pair of accessible colours supplies the bouquet generator and
its adjoint. Each bouquet test on a doubled wire lifts to an ambient
test on the same doubled wire, so joint ranks persist there as well. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Matrix Pauli

variable {C D : Type} [DecidableEq C] (e : Bool ↪ C)

namespace SealShape

def pair (D : Type) : Placement C D (D × D) :=
  (spot D (e false,false)).pair (spot D (e true,false))

def input (D : Type) : Bundle.Match (pair e D).bundle (extend e base) :=
  fun c =>
    { toFun := Sum.elim (fun p => ⟨⟨false,p.property⟩,p.val⟩)
        (fun p => ⟨⟨true,p.property⟩,p.val⟩)
      invFun := fun p => match p with
        | ⟨⟨false,h⟩,u⟩ => .inl ⟨u,h⟩
        | ⟨⟨true,h⟩,u⟩ => .inr ⟨u,h⟩
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨⟨_|_,_⟩,_⟩ <;> rfl }

def spotPort (D : Type) (i : Bool × Bool) (c : C) :
    (extend e (spot D i).bundle).port c ≃ (spot D (e i.1,i.2)).bundle.port c where
  toFun p := ⟨p.2.val,(congrArg e p.2.property).trans p.1.property⟩
  invFun p := ⟨⟨i.1,p.property⟩,⟨p.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨b,h⟩,⟨u,hb⟩⟩
    change i.1 = b at hb
    subst b
    rfl
  right_inv _ := rfl

def output (D : Type) (i : Bool × Bool) :
    Bundle.Match (extend e ((spot D i).pair (spot D i)).bundle)
      ((spot D (e i.1,i.2)).pair (spot D (e i.1,i.2))).bundle :=
  fun c => (join e (spot D i).bundle (spot D i).bundle c).trans
    (Equiv.sumCongr (spotPort e D i c) (spotPort e D i c))

variable [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D]
  {U : Op C D} {M : Channel.Op (D × D)}

theorem access (H : Physical (start U)) (hM : (pair e D).Allows (start U) M) :
    ∀ G ∈ Bouquet.starters (fourOfGate M),OpenCone (start U) (extend e base) (gate e G) := by
  have t : OpenCone (start U) (extend e base)
      (gate e (Cook.Directed.physical (fourOfGate M))) :=
    OpenCone.relabel hM (input e D) (input e D)
  rintro _ ⟨l,rfl⟩
  cases l with
  | tensor b =>
    cases b
    · exact t
    · exact t.adjoint H.adjoint
  | identity =>
    have one : gate e (1 : Gate base D) = 1 := by
      ext x y
      simp [gate,Matrix.one_apply]
    change OpenCone (start U) (extend e base) (gate e (1 : Gate base D))
    rw [one]
    obtain ⟨a,ha,h⟩ := realized_one (extend e base) H.identity H.ports
    exact OpenCone.of_scaled h ha

theorem shape_at (H : Physical (start U)) (hM : (pair e D).Allows (start U) M)
    (i : Bool × Bool) {N : Channel.Op (D × D)}
    (h : let P := spot D i
         Shape (Bouquet.starters (fourOfGate M)) (P.pair P).bundle ((P.pair P).encode N)) :
    ((spot D (e i.1,i.2)).pair (spot D (e i.1,i.2))).Allows (start U) N :=
  (lift_shape e (access e H hM) h).relabel (output e D i) (output e D i)

omit [Fintype D] [Nonempty D] in
theorem starter_adjoint {T : Four D} {G : Gate base D} (h : G ∈ Bouquet.starters T) :
    Gᴴ ∈ Bouquet.starters T := by
  obtain ⟨l,rfl⟩ := h
  cases l with
  | identity => exact ⟨.identity,conjTranspose_one.symm⟩
  | tensor b =>
    cases b
    · exact ⟨.tensor true,rfl⟩
    · exact ⟨.tensor false,(conjTranspose_conjTranspose _).symm⟩

end SealShape

variable [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D]
  {U : Op C D} {M : Channel.Op (D × D)}

theorem physical_of_sealed (H : Physical (start U))
    (hM : ((spot D (e false,false)).pair (spot D (e true,false))).Allows (start U) M) :
    Physical (Bouquet.starters (fourOfGate M)) := by
  apply physical_of_wireRankStable (S := Bouquet.starters (fourOfGate M))
    ⟨.identity,rfl⟩ (fun _ => ⟨()⟩)
    (fun _ h => (one_shape (SealShape.starter_adjoint h)).openCone)
  intro i A N ht hn hav hl hr
  exact wireRankStable_of_physical H (e i.1,i.2) ht hn
    (hav.mono (fun _ h => allows_of_shapes (fun hh => SealShape.shape_at e H hM i hh) h)) hl hr

end Holant.Many
