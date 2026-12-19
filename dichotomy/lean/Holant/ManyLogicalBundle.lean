import Holant.ManyBundleMarginal

/-! Expand both copies of an arbitrary signed placement into their physical
positions. A logical input or output bundle can contain both physical
orientations. The realigned joint marginal is the ordinary pure-state
marginal on the union of the corresponding positions. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Channel Pauli Pauli.Change Matrix
open scoped MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Nonempty D] (P : Placement C D X)

abbrev DoublePorts := PhysicalPorts (P.pair P).bundle

/-- A physical position records which copy it lies in, its logical side,
and its original port. -/
def logicalSlots : DoublePorts P ≃ (Bool × Bool) × (Σ c, P.bundle.port c) where
  toFun
    | (⟨c, .inl p⟩,b) => ((false,if P.sign c p then !b else b),⟨c,p⟩)
    | (⟨c, .inr p⟩,b) => ((true,if P.sign c p then !b else b),⟨c,p⟩)
  invFun
    | ((false,b),⟨c,p⟩) => (⟨c,.inl p⟩,if P.sign c p then !b else b)
    | ((true,b),⟨c,p⟩) => (⟨c,.inr p⟩,if P.sign c p then !b else b)
  left_inv := by
    rintro ⟨⟨c,p|p⟩,b⟩ <;> cases h : P.sign c p <;> cases b <;> simp [h]
  right_inv := by
    rintro ⟨⟨_ | _,b⟩,⟨c,p⟩⟩ <;> cases h : P.sign c p <;> cases b <;> simp [h]

def legSet (i : Bool × Bool) : Finset (DoublePorts P) :=
  Finset.univ.filter fun p => (logicalSlots P p).1 = i

omit [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem leg_disjoint {i j : Bool × Bool} (h : i ≠ j) : Disjoint (legSet P i) (legSet P j) := by
  rw [Finset.disjoint_left]
  intro a hi hj
  simp only [legSet,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  exact h (hi.symm.trans hj)

/-- Read one logical bundle from the ambient physical assignment. -/
def legBundle (i : Bool × Bool) : Change.Bundle (fun _ : DoublePorts P => D) (legSet P i) X where
  read a := P.basis (fun c p => a ((logicalSlots P).symm (i,⟨c,p⟩)))
  onto x := by
    let a : DoublePorts P → D := fun q => P.basis.symm x (logicalSlots P q).2.1 (logicalSlots P q).2.2
    refine ⟨a, ?_⟩
    apply P.basis.symm.injective
    rw [Equiv.symm_apply_apply]
    funext c p
    change P.basis.symm x (logicalSlots P ((logicalSlots P).symm (i,⟨c,p⟩))).2.1
      (logicalSlots P ((logicalSlots P).symm (i,⟨c,p⟩))).2.2 = _
    rw [Equiv.apply_symm_apply]
  eq a b := by
    rw [P.basis.injective.eq_iff]
    constructor
    · intro h q hq
      have hi : (logicalSlots P q).1 = i := (Finset.mem_filter.mp hq).2
      have he : logicalSlots P q = (i,(logicalSlots P q).2) := Prod.ext hi rfl
      have hq' : (logicalSlots P).symm (i,(logicalSlots P q).2) = q :=
        (congrArg (logicalSlots P).symm he).symm.trans (Equiv.symm_apply_apply _ _)
      have ht := congrFun (congrFun h (logicalSlots P q).2.1) (logicalSlots P q).2.2
      change a ((logicalSlots P).symm (i,(logicalSlots P q).2)) =
        b ((logicalSlots P).symm (i,(logicalSlots P q).2)) at ht
      rwa [hq'] at ht
    · intro h
      funext c p
      apply h
      simp [legSet]

def copySet (b : Bool) : Finset (DoublePorts P) := legSet P (b,false) ∪ legSet P (b,true)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem copy_compl : (copySet P false)ᶜ = copySet P true := by
  ext q
  rcases h : (logicalSlots P q).1 with ⟨_|_,_|_⟩ <;> simp [copySet,legSet,h]

/-- Read the logical input and output assignments of one copy. -/
def copyBundle (b : Bool) : Change.Bundle (fun _ : DoublePorts P => D) (copySet P b) (X × X) :=
  (legBundle P (b,false)).pair (legBundle P (b,true))
    (leg_disjoint P (fun h => Bool.false_ne_true (congrArg Prod.snd h))) rfl

omit [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem gateKet_encode (M : Channel.Op (X × X)) (x : DoublePorts P → D) :
    gateKet ((P.pair P).encode M) x =
      M (((legBundle P (false,false)).read x),((legBundle P (true,false)).read x))
        (((legBundle P (false,true)).read x),((legBundle P (true,true)).read x)) := by
  have hs (b k : Bool) : (fun c (p : P.bundle.port c) =>
      if P.sign c p then x (⟨c,if k then .inr p else .inl p⟩,!b)
      else x (⟨c,if k then .inr p else .inl p⟩,b)) =
      fun c p => x ((logicalSlots P).symm ((k,b),⟨c,p⟩)) := by
    funext c p
    cases k <;> cases h : P.sign c p <;> simp [logicalSlots,h]
  let leg (k b : Bool) : State P.bundle D := fun c p =>
    if P.sign c p then x (⟨c,if k then .inr p else .inl p⟩,!b)
    else x (⟨c,if k then .inr p else .inl p⟩,b)
  change M (P.basis (leg false false),P.basis (leg true false))
      (P.basis (leg false true),P.basis (leg true true)) =
    M (P.basis _,P.basis _) (P.basis _,P.basis _)
  have hr (k b : Bool) : P.basis (leg k b) = (legBundle P (k,b)).read x :=
    congrArg P.basis (hs b k)
  exact congrArg₂ M
    (Prod.ext (hr false false) (hr true false)) (Prod.ext (hr false true) (hr true true))

variable [Fintype X]

/-- The realignment regards the output and input of each whole bundle as a
single row or column index. -/
def gateRealign (M : Channel.Op (X × X)) : Channel.Op (X × X) :=
  Matrix.of fun a b => M (a.1,b.1) (a.2,b.2)

omit [Fintype X] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem gate_unfold (M : Channel.Op (X × X)) :
    unfoldAt (gateKet ((P.pair P).encode M)) (copyBundle P false) (copyBundle P true)
      (copy_compl P).symm = gateRealign M := by
  ext a b
  let e := (copyBundle P false).split (copyBundle P true) (copy_compl P).symm
  let x := e.symm (a,b)
  obtain ⟨ha,hb⟩ := (copyBundle P false).read_split (copyBundle P true) (copy_compl P).symm a b
  have ha' : ((legBundle P (false,false)).read x,(legBundle P (false,true)).read x) = a := ha
  have hb' : ((legBundle P (true,false)).read x,(legBundle P (true,true)).read x) = b := hb
  change gateKet ((P.pair P).encode M) x = _
  exact (gateKet_encode P M x).trans (congrArg₂ (gateRealign M) ha' hb')

omit [DecidableEq D] in
theorem gate_reduced (M : Channel.Op (X × X)) :
    reduced (gateKet ((P.pair P).encode M)) (copyBundle P false) =
      gateRealign M * (gateRealign M)ᴴ := by
  rw [reduced_eq _ _ (copyBundle P true) (copy_compl P).symm,gate_unfold]

end Holant.Many
