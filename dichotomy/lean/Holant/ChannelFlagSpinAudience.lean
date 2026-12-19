import Holant.ChannelFlagSpinSystem

/-!
# Local audiences after a change of basis

Witnesses are transported one context at a time. In particular no
choice of a common sheet at two occurrences of a loop is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Finset Controlled Pauli Cook.Directed
open scoped Classical Kronecker

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype X] [DecidableEq X] {W : C → View ℂ D} (hw : ∀ c,(W c).Isometry)
    (A : Replay.Audience C D) {R : Placement C D X} {T U : Replay.System C D}

def audience : Replay.Audience C D where
  ctx P := system W hw '' A.ctx P

theorem single {M : Op ℂ D} {c : C} :
    (audience hw A).single (position D c) M ↔
      A.single (position D c) (conj (W c).g M) := by
  constructor
  · intro h T ht
    have he := h _ ⟨T,ht,rfl⟩
    rwa [system_iff,position,induced_spot] at he
  rintro h _ ⟨T,ht,rfl⟩
  rw [system_iff,position,induced_spot]
  exact h _ ht

theorem double {M : Op ℂ (X × X)} :
    (audience hw A).double R M ↔
      A.double R (conj ((induced W R).pair (induced W R)).g M) := by
  constructor
  · intro h T ht
    have he := h _ ⟨T,ht,rfl⟩
    rwa [system_iff,induced_pair] at he
  rintro h _ ⟨T,ht,rfl⟩
  rw [system_iff,induced_pair]
  exact h _ ht

theorem twice {M : Op ℂ (D × D)} {c : C} :
    (audience hw A).double (position D c) M ↔
      A.double (position D c) (conj ((W c).pair (W c)).g M) := by
  rw [double,position,induced_spot]

theorem dual {a b : C} (h : A.DualAt (position D a) (position D b) (Equiv.refl D))
    (e : W b = (W a).dual) :
    (audience hw A).DualAt (position D a) (position D b) (Equiv.refl D) := by
  constructor
  · intro M hm
    rw [single] at hm ⊢
    rw [e]
    change A.single _ (conj (W a).dual.g Mᵀ)
    rw [View.adjoint]
    exact h.one hm
  intro M hm
  rw [twice] at hm ⊢
  rw [e,← View.dual_pair]
  change A.double _ (conj ((W a).pair (W a)).dual.g Mᵀ)
  rw [View.adjoint]
  exact h.two hm

theorem full (R : Placement C D X)
    (h : A.double R (Slot.flipGate (Equiv.prodComm X X))) :
    (audience hw A).double R (Slot.flipGate (Equiv.prodComm X X)) := by
  rw [double]
  let G := induced W R
  change A.double R (conj (G.pair G).g (swap ℂ X))
  rw [conj,← swap_commutes,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one]
  exact h

omit [Fintype X] [DecidableEq X] in
theorem agrees (h : Replay.Audience.agrees R T U) :
    Replay.Audience.agrees R (system W hw T) (system W hw U) := by
  let _ : Fintype X := Fintype.ofEquiv _ R.basis
  constructor
  · intro M hm
    rw [system_iff] at hm ⊢
    exact h.1 _ hm
  intro M hm
  rw [system_iff] at hm ⊢
  exact h.2 _ hm

theorem arithmetic (h : Arithmetic T) : Arithmetic (system W hw T) where
  inv := h.inv
  scale := by
    intro X P B z hz hb
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [system_iff] at hb ⊢
    rw [conjugate_scalar]
    exact h.scale hz hb
  sub := by
    intro X P B C hb hc
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [system_iff] at hb hc ⊢
    simp only [conj,Matrix.mul_sub,Matrix.sub_mul]
    exact h.sub hb hc

theorem localAt {I : Type} {B : I → Type} {P : ∀ i, Placement C D (B i)}
    {usable ready : Replay.System C D → Prop}
    (h : A.localAt P usable) (ht : ∀ T,usable T → ready (system W hw T)) :
    (audience hw A).localAt P ready := by
  rintro i _ ⟨T,hT,rfl⟩
  obtain ⟨S,hs,he,hj⟩ := h i T hT
  refine ⟨_,ht S hs,agrees hw he,fun j => ?_⟩
  obtain ⟨U,hu,hl⟩ := hj j
  exact ⟨_,⟨_,hu,rfl⟩,agrees hw hl⟩

end Holant.Channel.Filtration.ReplayOp.Spin
