import Holant.SealShape
import Holant.SealBouquet

/-! Folding both colours of a bouquet onto one edge of the base.
The Boolean tag of each port is retained even though its ambient colour
is the same. This allows the two loops to be wired independently. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many.FoldLoops
open Cook.Directed Matrix Pauli

variable {C D W : Type} [DecidableEq C] (k : C) {A H E : Bundle Bool}

def fold (A : Bundle Bool) : Bundle C where
  port c := Σ b : {_b : Bool // k = c}, A.port b.val

def read (A : Bundle Bool) (D : Type) : State (fold k A) D ≃ State A D where
  toFun x b p := x k ⟨⟨b,rfl⟩,p⟩
  invFun x _ p := x p.1.val p.2
  left_inv := by
    intro x
    funext c p
    obtain ⟨⟨b,h⟩,p⟩ := p
    subst c
    rfl
  right_inv _ := rfl

def gate (M : Gate A D) : Gate (fold k A) D :=
  M.submatrix (read k A D) (read k A D)

def join (A H : Bundle Bool) :
    Bundle.Match (fold k (A.join H)) ((fold k A).join (fold k H)) :=
  fun c => Equiv.sigmaSumDistrib (fun b : {_b : Bool // k = c} => A.port b.val)
    (fun b : {_b : Bool // k = c} => H.port b.val)

def wire (p : ∀ b, W × A.port b ≃ E.port b ⊕ H.port b) (c : C) :
    W × (fold k A).port c ≃ (fold k E).port c ⊕ (fold k H).port c :=
  let e : W × (fold k A).port c ≃ Σ b : {_b : Bool // k = c}, W × A.port b.val :=
    ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩,fun x => (x.2.1,⟨x.1,x.2.2⟩),
      fun _ => rfl,fun _ => rfl⟩
  e.trans ((Equiv.sigmaCongrRight fun b : {_b : Bool // k = c} => p b.val).trans (join k E H c))

theorem coordinates (p : ∀ b, W × A.port b ≃ E.port b ⊕ H.port b)
    (z : State (fold k E) D) (x : State (fold k H) D) (w : W) :
    read k A D (Block.coordinates (wire k p) z x w) =
      Block.coordinates p (read k E D z) (read k H D x) w := by
  funext b u
  change Sum.elim (z k) (x k) (join k E H k ⟨⟨b,rfl⟩,p b (w,u)⟩) =
    Sum.elim (read k E D z b) (read k H D x b) (p b (w,u))
  cases p b (w,u) <;> rfl

theorem lift_shape [Fintype C] [Fintype D] {B : Bundle C} {S : Set (Gate B D)}
    {T : Set (Gate A D)} (access : ∀ G ∈ T, OpenCone S (fold k A) (gate k G))
    {N : Gate H D} (h : Shape T H N) : OpenCone S (fold k H) (gate k N) := by
  obtain ⟨W,hW,E,J,labels,rfl⟩ := h
  let K : Block (fold k A) (fold k H) (fold k E) W (Gate A D) :=
    ⟨J.label,wire k J.entry,wire k J.exit⟩
  have e : K.value (gate k) = gate k (J.value id) := by
    ext x y
    simp only [K,Block.value,gate,Matrix.of_apply,Matrix.submatrix_apply]
    apply Fintype.sum_equiv (read k E D)
    intro z
    simp only [coordinates,id_eq]
  rw [← e]
  exact OpenCone.block K _ (fun w => access _ (labels w))

abbrev pair (D : Type) (i : C × Bool) := (spot D i).pair (spot D i)

def input (D : Type) (i : C × Bool) :
    Bundle.Match (pair D i).bundle (fold i.1 base) :=
  fun _ =>
    { toFun := Sum.elim (fun p => ⟨⟨false,p.property⟩,p.val⟩)
        (fun p => ⟨⟨true,p.property⟩,p.val⟩)
      invFun := fun p => match p with
        | ⟨⟨false,h⟩,u⟩ => .inl ⟨u,h⟩
        | ⟨⟨true,h⟩,u⟩ => .inr ⟨u,h⟩
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨⟨_|_,_⟩,_⟩ <;> rfl }

theorem input_gate (i : C × Bool) (M : Gate (pair D i).bundle D) :
    Bundle.relabel (input D i) (input D i) M =
      gate i.1 (Cook.Directed.physical (orderedFour (spotPairSlots D i) M)) := by
  ext x y
  change M _ _ = M _ _
  congr 1 <;> funext c p <;> rcases p with ⟨⟨⟩,h⟩ | ⟨⟨⟩,h⟩ <;> cases h <;> rfl

def spotPort (D : Type) (i : Bool × Bool) (c : C) :
    (fold k (spot D i).bundle).port c ≃ (spot D (k,i.2)).bundle.port c where
  toFun p := ⟨p.2.val,p.1.property⟩
  invFun p := ⟨⟨i.1,p.property⟩,⟨p.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨b,h⟩,⟨u,hb⟩⟩
    change i.1 = b at hb
    subst b
    rfl
  right_inv _ := rfl

def output (D : Type) (i : Bool × Bool) :
    Bundle.Match (fold k (pair D i).bundle) (pair D (k,i.2)).bundle :=
  fun c => (join k (spot D i).bundle (spot D i).bundle c).trans
    (Equiv.sumCongr (spotPort k D i c) (spotPort k D i c))

variable [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D] {U : Op C D}
    (i : C × Bool) {M : Gate (pair D i).bundle D}

theorem access (H : Physical (start U)) (hM : OpenCone (start U) (pair D i).bundle M) :
    ∀ G ∈ Bouquet.starters (orderedFour (spotPairSlots D i) M),
      OpenCone (start U) (fold i.1 base) (gate i.1 G) := by
  have t := hM.relabel (input D i) (input D i)
  rw [input_gate] at t
  rintro _ ⟨l,rfl⟩
  cases l with
  | tensor b =>
    cases b
    · exact t
    · exact t.adjoint H.adjoint
  | identity =>
    have one : gate i.1 (1 : Gate base D) = 1 := by
      ext x y
      simp [gate,Matrix.one_apply]
    change OpenCone (start U) (fold i.1 base) (gate i.1 (1 : Gate base D))
    rw [one]
    obtain ⟨a,ha,h⟩ := realized_one (fold i.1 base) H.identity H.ports
    exact OpenCone.of_scaled h ha

theorem shape_at (H : Physical (start U)) (hM : OpenCone (start U) (pair D i).bundle M)
    (j : Bool × Bool) {N : Channel.Op (D × D)}
    (h : Shape (Bouquet.starters (orderedFour (spotPairSlots D i) M))
      (pair D j).bundle ((pair D j).encode N)) :
    (pair D (i.1,j.2)).Allows (start U) N :=
  (lift_shape i.1 (access i H hM) h).relabel (output i.1 D j) (output i.1 D j)

theorem passes (H : Physical (start U)) (hM : OpenCone (start U) (pair D i).bundle M) :
    Directed.PassesBase (orderedFour (spotPairSlots D i) M) := by
  apply Seal.passes_of_starters
  apply physical_of_wireRankStable (S := Bouquet.starters (orderedFour (spotPairSlots D i) M))
    ⟨.identity,rfl⟩ (fun _ => ⟨()⟩)
    (fun _ h => (one_shape (SealShape.starter_adjoint h)).openCone)
  intro j A N ht hn hav hl hr
  exact wireRankStable_of_physical H (i.1,j.2) ht hn
    (hav.mono (fun _ h => allows_of_shapes (fun hh => shape_at i H hM j hh) h)) hl hr

end Holant.Many.FoldLoops
