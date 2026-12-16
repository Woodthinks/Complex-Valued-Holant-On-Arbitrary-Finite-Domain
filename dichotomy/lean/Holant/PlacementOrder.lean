import Holant.PlacementProduct

/-! The order witness contains the port permutations inducing a given
permutation of the logical state space. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Channel Channel.Mixing Matrix
variable {C D X Y Z U : Type} {A : Bundle C}
namespace Placement

def view (P : Placement C D X) (x y : State P.bundle D) :=
  P.basis (flip P.sign x y)

def Order (P : Placement C D X) (Q : Placement C D Y) (e : X ≃ Y) : Prop :=
  ∃ p : Match Q.bundle P.bundle, ∀ x y, Q.view (pull p x) (pull p y) = e (P.view x y)

variable {P : Placement C D X} {Q : Placement C D Y}
  {R : Placement C D Z} {V : Placement C D U} {e : X ≃ Y} {f : Z ≃ U}

theorem Order.inverse (h : Order P Q e) : Order Q P e.symm := by
  obtain ⟨p,hp⟩ := h
  let q : Match P.bundle Q.bundle := fun c => (p c).symm
  refine ⟨q,fun x y => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply,← hp]
  change Q.view (pull p ((pull p).symm x)) (pull p ((pull p).symm y)) = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem Order.seq {t : Y ≃ Z} (h : Order P Q e) (k : Order Q R t) : Order P R (e.trans t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨fun c => (q c).trans (p c),fun x y => ?_⟩
  exact (hq (pull p x) (pull p y)).trans (congrArg t (hp x y))

theorem Order.parallel (h : Order P Q e) (k : Order R V f) :
    Order (P.pair R) (Q.pair V) (e.prodCongr f) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨fun c => Equiv.sumCongr (p c) (q c),fun x y => ?_⟩
  exact Prod.ext (hp (separate _ _ _ x).1 (separate _ _ _ y).1)
    (hq (separate _ _ _ x).2 (separate _ _ _ y).2)

theorem Order.move [Fintype C] [DecidableEq C] [Fintype D]
    {S : Set (Gate A D)} (h : Order P Q e) {M : Op Y} (hm : Q.Allows S M) :
    P.Allows S (M.submatrix e e) := by
  obtain ⟨p,hp⟩ := h
  have he : P.encode (M.submatrix e e) = relabel p p (Q.encode M) := by
    ext x y
    change M (e (P.view x y)) (e (P.view y x)) =
      M (Q.view (pull p x) (pull p y)) (Q.view (pull p y) (pull p x))
    rw [hp,hp]
  rw [Allows,he]
  exact OpenCone.relabel hm p p

variable {ι : Type} {β : ι → Type} (p : ∀ i, Placement C D (β i))

def fold : {X : Type} → Tag β X → Placement C D X
  | _,.atom i => p i
  | _,.pair a b => (fold a).pair (fold b)

theorem arrange {a : Tag β X} {b : Tag β Y} (h : Arrange a b e) :
    Order (fold p a) (fold p b) e := by
  induction h with
  | same _ => exact ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩
  | swap _ _ => exact ⟨fun _ => Equiv.sumComm _ _,fun _ _ => rfl⟩
  | assoc _ _ _ => exact ⟨fun _ => (Equiv.sumAssoc _ _ _).symm,fun _ _ => rfl⟩
  | inverse _ ih => exact ih.inverse
  | seq _ _ ih jh => exact ih.seq jh
  | parallel _ _ ih jh => exact ih.parallel jh

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]

def returns {S : Set (Gate A D)} (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (ha : ∀ T ∈ S, OpenCone S A Tᴴ) : TypedReturns β where
  gates a := {M | (fold p a).Allows S M}
  one := allows_one one inh
  mul _ hm _ hn := Allows.mul hm hn
  adj _ hm := Allows.adjoint hm ha
  pair _ hm _ hn := Allows.pair hm hn
  trace _ hm := Allows.left hm
  order e _ hm := (arrange p e).move hm

end Placement
end Holant.Cook.Directed
