import Holant.ScalarCoverMatching

/-! The physical phase-free book contraction on any finite cover equals
the matching sum of the displayed virtual rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan
open Matrix Channel Cook.Directed Change
open Many.Local Torus
open Channel.Filtration.Local (Directions)
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} (P : Plan pin A F)

theorem view_paired (hσ : N.σ = Many.Local.other pin) (he : ∀ q, N.e q = Equiv.refl D)
    (hd : W.Dual r A) (hf : W.Opposite F)
    (w t : ∀ v, Directions (r.localDirections v)) :
    ∃ B : Viewed P, ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ := by
  obtain ⟨U,hi,hu,hc,_⟩ := r.spin_chart pin w t hσ he P.u P.unitary
  have h : Aligned N.sides pin := by
    intro u
    change pin (N.σ u.val) = _
    rw [hσ,Many.Local.apply_other]
    rfl
  refine ⟨⟨U,hi,hc,fun q => Profile.PortFrame.identify (portAt_head h hd hf he hu q).symm⟩,?_⟩
  intro e
  apply hu
  rw [pin.apply_symm_apply,pin.apply_symm_apply]
  rfl

namespace Viewed
variable {P} (B : P.Viewed) {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem cover_phaseFree_matching {f : Input ℂ D I} {L : Set ℂ}
    (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ)
    (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v) :
    let p := liftPin pin edge
    let a (u : Ω × V) := (x u.1 u.2).val
    let word (u : Ω × V) := B.word u.2 (a u)
    trace (tensor p (fun u => (book u.2).phaseFree (x u.1 u.2))) =
      ∑ y : ∀ u : Ω × V, Config (W.Row u.2 (a u)),
        (∏ u, (book u.2).g (x u.1 u.2) (y u)) *
          ∏ e, if endpoint p word y e false = endpoint p word y e true then 1 else 0 := by
  dsimp only
  rw [← spin_cover_trace pin edge B.U B.iso hU]
  have he (u : Ω × V) : kron (fun i => B.U ⟨u.2,i⟩) *ᵥ (book u.2).phaseFree (x u.1 u.2) =
      Channel.Filtration.Controlled.inc ℂ (B.word u.2 (x u.1 u.2).val) *ᵥ
        (book u.2).g (x u.1 u.2) := B.spin_phaseFree u.2 (book u.2) (x u.1 u.2)
  simp_rw [he]
  exact trace_incidence_matching (liftPin pin edge) (fun u => B.word u.2 (x u.1 u.2).val)
    (fun u => (book u.2).g (x u.1 u.2))

end Viewed
end Holant.Pauli.Sites.Selection.Plan
