import Holant.ChannelFlagSaturatedTest

/-! Saturation by a family of coordinate systems.
Only the selected port has to be held fixed in each local test. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Finset Controlled Pauli Cook.Directed
open scoped Classical Kronecker

variable {C D V k Z : Type} {I : V → Type} [Field k]
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {A : Replay.Audience (Σ u,I u) D} {v : Descent.Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {f h : Physical.Input ℂ D I}


variable {W : Z → (Σ u,I u) → View ℂ D} (hw : ∀ z p,(W z p).Isometry)


def saturate (A : Replay.Audience (Σ u,I u) D) : Replay.Audience (Σ u,I u) D where
  ctx P := {T | ∃ z,T ∈ (audience (hw z) A).ctx P}

theorem reads_one {p : Σ u,I u} {M : Channel.Op D}
    (h : (saturate hw A).single (position D p) M) (z : Z) :
    (audience (hw z) A).single (position D p) M := fun _ ht => h _ ⟨z,ht⟩

theorem reads_two {p : Σ u,I u} {M : Channel.Op (D × D)}
    (h : (saturate hw A).double (position D p) M) (z : Z) :
    (audience (hw z) A).double (position D p) M := fun _ ht => h _ ⟨z,ht⟩

theorem saturated_dual {p q : Σ u,I u}
    (h : A.DualAt (position D p) (position D q) (Equiv.refl D))
    (he : ∀ z,∃ w,W z q = (W w p).dual) :
    (saturate hw A).DualAt (position D p) (position D q) (Equiv.refl D) := by
  constructor
  · rintro M hm T ⟨z,hz⟩
    obtain ⟨w,hwz⟩ := he z
    have ht := h.one ((single (hw w) A).mp (reads_one hw hm w))
    refine (single (hw z) A).mpr ?_ _ hz
    rw [hwz]
    change A.single _ (conj (W w p).dual.g Mᵀ)
    rw [View.adjoint]
    exact ht
  rintro M hm T ⟨z,hz⟩
  obtain ⟨w,hwz⟩ := he z
  have ht := h.two ((twice (hw w) A).mp (reads_two hw hm w))
  refine (twice (hw z) A).mpr ?_ _ hz
  rw [hwz,← View.dual_pair]
  change A.double _ (conj ((W w p).pair (W w p)).dual.g Mᵀ)
  rw [View.adjoint]
  exact ht

theorem readable_saturated (ha : Readable pin v h A)
    (hx : ∀ u (i : I u) z,∃ t,W t ⟨u,i⟩ = W z ⟨u,i⟩ ∧
      ∃ c : ℂ,star c * c = 1 ∧ matrix (W t) u *ᵥ f u = c • h u)
    (hd : ∀ a b,pin b = ((pin a).1,!(pin a).2) → ∀ z,∃ w,W z b = (W w a).dual) :
    Readable pin v f (saturate hw A) where
  dual a b h := saturated_dual hw (ha.dual a b h) (hd a b h)
  full P := by
    rintro T ⟨z,hz⟩
    exact full (hw z) A P (ha.full P) T hz
  local_test u := by
    rintro i _ ⟨z,T,hT,rfl⟩
    obtain ⟨t,heq,hg⟩ := hx u i z
    obtain ⟨R,hr,he,hj⟩ := ha.local_test u i T hT
    refine ⟨_,⟨probe_phase (hw t) u hg hr.1,arithmetic (hw t) hr.2⟩,
      agrees_on (hw t) (hw z) he heq,fun j => ?_⟩
    obtain ⟨U,hu,hl⟩ := hj j
    exact ⟨_,⟨t,U,hu,rfl⟩,agrees (hw t) hl⟩
  retained := by
    rintro X P _ ⟨z,T,hT,rfl⟩
    exact ⟨(ha.retained P T hT).1,arithmetic (hw z) (ha.retained P T hT).2⟩

end Holant.Channel.Filtration.ReplayOp.Spin
