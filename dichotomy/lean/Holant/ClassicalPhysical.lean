import Holant.ClassicalReadout

/-!
# Positive tests on physical placements

The only assumptions here concern the unrefined directed placement cone.
They imply the elementary evaluation pair and the complete physical
incidence test for every matched matrix-wire sector decomposition.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {A : Bundle C} {S : Set (Gate A D)}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}

structure Physical (S : Set (Gate A D)) : Prop where
  identity : 1 ∈ S
  ports : ∀ c, Nonempty (A.port c)
  adjoint : ∀ L ∈ S, OpenCone S A Lᴴ
  positive : ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (P : Placement C D X) (Q : Placement C D Y) {R : Op (X × Y)},
    (P.pair Q).Allows S R → Reader.Pass R

namespace Physical

variable (H : Physical S)

def ends (P : Placement C D X) : Bool → Placement C D X
  | false => P
  | true => P.dual

def matrices (P : Placement C D X) := P.pair P.dual

def returns (P : Placement C D X) :=
  Placement.returns (β := fun _ : Bool => X) (ends P) H.identity H.ports H.adjoint

abbrev tag (X : Type) (b : Bool) := Mixing.Tag.atom (B := fun _ : Bool => X) b

abbrev operator (X : Type) := (tag X false).pair (tag X true)

include H in
omit [Fintype X] in
theorem wire (P : Placement C D X) :
    Triangle.wire X ∈ (H.returns P).gates (operator X) := by
  have h : (P.pair P.dual).Allows S 1 := Placement.allows_one H.identity H.ports
  have he : Register.reverseLast (shuffle (1 : Op (X × X))) = Triangle.wire X := by
    ext ⟨x,y⟩ ⟨u,v⟩
    by_cases h : x = y <;> simp [Register.reverseLast,shuffle,Triangle.wire,Triangle.delta,
      Matrix.one_apply,h]
  rw [← he]
  exact h.turn.reverse

include H in
omit [Fintype X] [DecidableEq X] in
theorem tests (P : Placement C D X)
    {U V : Type} [Fintype U] [Fintype V]
    (u : Mixing.Tag (fun _ : Bool => X) U) (v : Mixing.Tag (fun _ : Bool => X) V) :
    Reader.PassesOn (H.returns P) u v :=
  fun _ h => H.positive (Placement.fold (ends P) u) (Placement.fold (ends P) v) h

variable [Nonempty X]

theorem project_formula {I : Type} [Fintype I] [Zero I] (L : Lines X I)
    (s : I) (E : Op (X × X)) (he : L.P.proj s = matrixProject E) (hs : Eᴴ = E) :
    E = (Fintype.card X : ℂ)⁻¹ • outer (L.U s) := by
  apply action_injective
  intro B
  have hu : E *ᵥ pack (L.U s) = pack (L.U s) := by
    have h := L.block s
    unfold Splitting.In at h
    rw [he] at h
    exact congrArg pack h
  have hb : trace ((L.U s)ᴴ * action E B) = trace ((L.U s)ᴴ * B) := by
    rw [← pack_trace,← pack_trace,action,LinearEquiv.apply_symm_apply,Matrix.dotProduct_mulVec]
    have he : star (pack (L.U s)) ᵥ* E = star (pack (L.U s)) := by
      simpa only [Matrix.star_mulVec,hs] using congrArg star hu
    rw [he]
  obtain ⟨c,hc⟩ := L.P.one_line L.positive (L.block s) (L.nz s) (L.P.idem s B)
  rw [he] at hc
  change action E B = c • L.U s at hc
  rw [hc,Matrix.mul_smul,L.unit,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at hb
  rw [action_smul,action_outer,← hb,smul_smul,mul_left_comm,
    inv_mul_cancel₀ (Splitting.card_ne (X := X)),mul_one,hc]

include H in
theorem basis (P : Placement C D X) {I U : Type}
    [Fintype I] [DecidableEq I] [Zero I] [Fintype U] [DecidableEq U]
    (E : I → Op (X × X)) (r : Reader E U) (h : Register.Resolution E)
    (L : Splitting X I) (he : ∀ i, L.proj i = matrixProject (E i))
    (gate : ((matrices P).pair (matrices P)).Allows S (Register.control E E)) :
    ∃ (_ : AddCommGroup I) (T : Projective X I),
      ∀ i, E i = (Fintype.card X : ℂ)⁻¹ • outer (T.U i) := by
  have hc := Triangle.cube_mem h L he (H.wire P) gate
  let a := operator X
  have hp := r.tested_product L L.weight L.weight_nonnegative L.weight_hits hc
    (H.tests P (a.pair a) a)
  let T := L.lines hp
  have hm : T.CommutationTest := r.tested_commuting h L L.weight L.weight_nonnegative
    L.weight_hits hc (H.tests P a a) hp
  exact ⟨T.group hm,T.projective hm,fun i => project_formula T i (E i) (he i) (h.adj i)⟩


end Physical

end Holant.Pauli

