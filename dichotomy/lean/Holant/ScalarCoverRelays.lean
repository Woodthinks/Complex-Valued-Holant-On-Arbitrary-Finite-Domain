import Holant.ChannelFlagWalkFlip
import Holant.ScalarCoverFrames
import Holant.ScalarBookRetained

/-! A pure pair on a cover followed by its physical wire is an original
leap. Its matrix is read in the chosen frames on either orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (ho : W.Opposite F)
  (u : Ω × V) (T : Block (f:=f) (F:=F) (A:=A) u.2 (x u.1 u.2).val)

def pairCoeffOf (p : T.ready.Pairs) (b : Bool) :
    Matrix (W.Row u.2 (x u.1 u.2).val (T.ready.tip p b))
      (W.Row u.2 (x u.1 u.2).val (T.ready.tip p (!b))) ℂ :=
  match b with
  | false => (T.Q p).W
  | true => (T.Q p).Wᵀ

abbrev atPairOf (p : T.ready.Pairs) (b : Bool) := B.axisPin edge ⟨u,T.ready.tip p b⟩

def pairAxisOf (p : T.ready.Pairs) (b : Bool) :
    Matrix (B.axisCarrier x (B.atPairOf edge x u T p b).1)
      (B.axisCarrier x (B.atPairOf edge x u T p (!b)).1) ℂ :=
  ((rowFrame F u.2 (x u.1 u.2).val (T.ready.tip p b)).val * pairCoeffOf x u T p b *
    (rowFrame F u.2 (x u.1 u.2).val (T.ready.tip p (!b))).valᵀ).submatrix
    (B.axisRead edge x h u (T.ready.tip p b)).symm
    (B.axisRead edge x h u (T.ready.tip p (!b))).symm

omit [Fintype Ω] [DecidableEq Ω] in
theorem pairAxisOf_true (q : T.ready.Pairs) :
    B.pairAxisOf edge x h u T q true = (B.pairAxisOf edge x h u T q false)ᵀ := by
  unfold pairAxisOf
  rw [Matrix.transpose_submatrix,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.mul_assoc]
  rfl

variable (p : T.ready.LeftOut (W.retainedAt f u.2 (x u.1 u.2).val))

abbrev pairCoeff (b : Bool) := pairCoeffOf x u T p.val b

abbrev atPair (b : Bool) := B.atPairOf edge x u T p.val b

abbrev pairAxis (b : Bool) := B.pairAxisOf edge x h u T p.val b

omit [Fintype Ω] [DecidableEq Ω] in
theorem pairAxis_false :
    B.pairAxis edge x h u T p false = (Book.pureRow (x u.1 u.2) T p).submatrix
      (B.axisRead edge x h u p.val.val.1).symm (B.axisRead edge x h u p.val.val.2).symm := rfl

omit [Fintype Ω] [DecidableEq Ω] in
theorem pairAxis_true :
    B.pairAxis edge x h u T p true = (B.pairAxis edge x h u T p false)ᵀ :=
  B.pairAxisOf_true edge x h u T p.val

omit [Fintype Ω] [DecidableEq Ω] [DecidableEq D] in
theorem leap_at_pair (q : T.ready.Pairs) (b : Bool) {z : W.Point}
    {M : Matrix (SpaceAt (W.point u.2 (x u.1 u.2).val (T.ready.tip q (!b)))) (SpaceAt z) ℂ}
    (e : W.Wire (W.point u.2 (x u.1 u.2).val (T.ready.tip q (!b))) z M) :
    let Q : Matrix (SpaceAt (W.point u.2 (x u.1 u.2).val (T.ready.tip q b)))
      (SpaceAt (W.point u.2 (x u.1 u.2).val (T.ready.tip q (!b)))) ℂ := pairCoeffOf x u T q b
    W.Leap f (W.point u.2 (x u.1 u.2).val (T.ready.tip q b)) z (Q * M) := by
  cases b
  · exact .pair u.2 (x u.1 u.2).val T.c T.ready _ _ q.property.1 (T.Q q) e
  change Matrix (SpaceAt (W.point u.2 (x u.1 u.2).val q.val.1)) (SpaceAt z) ℂ at M
  obtain ⟨Q,hQ⟩ := Change.Paired.reverse_step (T.Q q)
  let R : Matrix (SpaceAt (W.point u.2 (x u.1 u.2).val q.val.2))
      (SpaceAt (W.point u.2 (x u.1 u.2).val q.val.1)) ℂ := (T.Q q).Wᵀ
  change W.Leap f (W.point u.2 (x u.1 u.2).val q.val.2) z (R * M)
  have hR : Q.W = R := hQ
  exact hR ▸ Leap.pair u.2 (x u.1 u.2).val T.c T.ready _ _ q.property.1.flip Q e

omit [Fintype Ω] [DecidableEq Ω] in
private theorem endFrame_at (q : AxisEnds (W:=W) (Ω:=Ω)) (z : W.Point)
    (hz : B.axisEndPoint edge x (B.axisPin edge q) = z)
    (V : Gauge.Rot (SpaceAt z)) (hv : HEq V (rowFrame F q.1.2 (x q.1.1 q.1.2).val q.2))
    (d : B.axisCarrier x (B.axisPin edge q).1 ≃ SpaceAt z)
    (hd : ∀ i, HEq (d i) ((B.axisRead edge x h q.1 q.2).symm i)) :
    HEq (B.endFrame edge x h (B.axisPin edge q)) (V.val.submatrix d id) := by
  subst z
  have hframe : V = chosen F (B.axisEndPoint edge x (B.axisPin edge q)) := by
    apply eq_of_heq
    have aux (a b : W.Point) (he : a = b) : HEq (chosen F a) (chosen F b) := by
      subst b
      rfl
    exact hv.trans (aux _ _ (B.axisEndPoint_at edge x q)).symm
  subst V
  have he : B.endRead edge x h (B.axisPin edge q) = d := by
    ext i
    apply eq_of_heq
    have hi := (B.axisRead_heq edge x h q.1 q.2 ((B.axisRead edge x h q.1 q.2).symm i)).symm
    rw [(B.axisRead edge x h q.1 q.2).apply_symm_apply] at hi
    exact (B.endRead_heq edge x h (B.axisPin edge q) i).trans (hi.symm.trans (hd i).symm)
  rw [← he]
  rfl

omit [Fintype Ω] [DecidableEq Ω] in
include h hal ho in
theorem pairAxisOf_leap (q : T.ready.Pairs) (b : Bool) :
    let s := B.atPairOf edge x u T q b
    let t := B.atPairOf edge x u T q (!b)
    let z := (t.1,!t.2)
    ∃ N : Matrix (SpaceAt (B.axisEndPoint edge x s)) (SpaceAt (B.axisEndPoint edge x z)) ℂ,
      W.Leap f (B.axisEndPoint edge x s) (B.axisEndPoint edge x z) N ∧
        B.pairAxisOf edge x h u T q b =
          B.endFrame edge x h s * N * (B.endFrame edge x h z)ᴴ := by
  let i := T.ready.tip q b
  let j := T.ready.tip q (!b)
  let s := B.axisPin edge ⟨u,i⟩
  let t := B.axisPin edge ⟨u,j⟩
  let z := (t.1,!t.2)
  obtain ⟨M,hM⟩ := B.axisEndPoint_wire edge x h hal t.1 t.2
  have hsrc := B.axisEndPoint_at edge x ⟨u,i⟩
  have htar := B.axisEndPoint_at edge x ⟨u,j⟩
  have helper (s₀ t₀ : W.Point) (hs : s₀ = W.point u.2 (x u.1 u.2).val i)
      (ht : t₀ = W.point u.2 (x u.1 u.2).val j)
      (M : Matrix (SpaceAt t₀) (SpaceAt (B.axisEndPoint edge x z)) ℂ)
      (hM : W.Wire t₀ (B.axisEndPoint edge x z) M) :
      ∃ Q : Matrix (SpaceAt s₀) (SpaceAt t₀) ℂ,
        HEq Q (pairCoeffOf x u T q b) ∧ W.Leap f s₀ (B.axisEndPoint edge x z) (Q*M) := by
    subst s₀
    subst t₀
    exact ⟨pairCoeffOf x u T q b, HEq.rfl, leap_at_pair x u T q b hM⟩
  obtain ⟨Q,hQ,hLeap⟩ := helper _ _ hsrc htar M hM
  refine ⟨Q*M,hLeap,?_⟩
  rw [← B.endFrame_pair_product edge x h s t.1 t.2 ho Q hM]
  have hS := endFrame_at B edge x h ⟨u,i⟩ _ hsrc (rowFrame F u.2 (x u.1 u.2).val i)
    HEq.rfl (B.axisRead edge x h u i).symm (fun _ => HEq.rfl)
  have hT := endFrame_at B edge x h ⟨u,j⟩ _ htar (rowFrame F u.2 (x u.1 u.2).val j)
    HEq.rfl (B.axisRead edge x h u j).symm (fun _ => HEq.rfl)
  have compare {X Y P Q P' Q' : Type} [p₀ : Fintype P] [q₀ : Fintype Q]
      [p₁ : Fintype P'] [q₁ : Fintype Q']
      (A : Matrix X P ℂ) (A' : Matrix X P' ℂ) (B : Matrix P Q ℂ) (B' : Matrix P' Q' ℂ)
      (C : Matrix Y Q ℂ) (C' : Matrix Y Q' ℂ)
      (hp : P = P') (hq : Q = Q') (ha : HEq A A') (hb : HEq B B') (hc : HEq C C') :
      A * B * Cᵀ = A' * B' * C'ᵀ := by
    subst P'
    subst Q'
    have ep : p₀ = p₁ := Subsingleton.elim _ _
    have eq : q₀ = q₁ := Subsingleton.elim _ _
    subst p₁
    subst q₁
    rw [eq_of_heq ha,eq_of_heq hb,eq_of_heq hc]
  rw [compare _ _ _ _ _ _ (congrArg SpaceAt hsrc) (congrArg SpaceAt htar) hS hQ hT]
  unfold pairAxisOf
  rw [Matrix.transpose_submatrix]
  rfl

omit [Fintype Ω] [DecidableEq Ω] in
include h hal ho in
theorem pairAxis_leap (b : Bool) :
    let s := B.atPair edge x u T p b
    let t := B.atPair edge x u T p (!b)
    let z := (t.1,!t.2)
    ∃ N : Matrix (SpaceAt (B.axisEndPoint edge x s)) (SpaceAt (B.axisEndPoint edge x z)) ℂ,
      W.Leap f (B.axisEndPoint edge x s) (B.axisEndPoint edge x z) N ∧
        B.pairAxis edge x h u T p b =
          B.endFrame edge x h s * N * (B.endFrame edge x h z)ᴴ :=
  B.pairAxisOf_leap edge x h hal ho u T p.val b

end Holant.Pauli.Sites.Selection.Plan.Viewed
