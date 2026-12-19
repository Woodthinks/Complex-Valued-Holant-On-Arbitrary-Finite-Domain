import Holant.ScalarBookBranches

/-! Original branch masses give strict stationary probabilities on the
occupied branches after the empirical positive and phase changes. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Conditional Slot Change Assembly Cook.Directed
open Many.Local PhaseFlow Torus
open Channel.Filtration.Physical (Input)
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} {P : Plan pin A F} {f : Input ℂ D I}

private theorem branch_charge_total (v : V) : ∑ a, W.branchCharge v a = 1 := by
  let E := W.E v
  have ht : ∑ a, Conditional.project E (N.ket v) a = N.ket v :=
    superpose E fun i => by
      change (∑ j,W.E v i j) * N.rho ⟨v,i⟩ = N.rho ⟨v,i⟩
      rw [(W.item ⟨v,i⟩).panel.total]
      exact (N.supports_rho ⟨v,i⟩).fixed
  have hs := family_sectors (fun i => (W.item ⟨v,i⟩).panel.sectors)
  have hm (a : W.LabelsAt v) : Flow.mass (Conditional.project E (N.ket v) a) =
      star (N.ket v) ⬝ᵥ Conditional.project E (N.ket v) a := by
    rw [Flow.mass,Conditional.project,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec,hs.adj,hs.idem]
  change (∑ a, Flow.mass (Conditional.project E (N.ket v) a) / Flow.mass (N.ket v)) = _
  simp_rw [hm]
  rw [← Finset.sum_div,← dotProduct_sum,ht,← Flow.mass,div_self (Flow.positive (N.live v)).ne']

omit [DecidableEq D] in
private theorem sum_occupied (hb : W.SameBranches f) (v : V)
    (g : W.LabelsAt v → ℂ) (hg : ∀ a, W.branchCharge v a = 0 → g a = 0) :
    (∑ a : Plan.Viewed.Occupied W f v, g a.val) = ∑ a, g a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => W.ketAt f v a ≠ 0) g]
  symm
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun a _ =>
    hg a.val (branch_zero v a.val (not_ne_iff.mp (mt (hb v a.val).mp a.property)))

namespace Plan.Viewed
variable (B : P.Viewed)

def branchProbability (a : Cell (Occupied W f)) : ℝ := (W.branchCharge a.1 a.2.val).re

private theorem branchMass (hb : W.SameBranches f) (e : C) (b : Bool)
    (j : W.J (headAt pin e)) :
    (B.branchNetwork f).mass branchProbability e b j =
      let q := pin.symm (e,b)
      let E := (W.item q).E ((B.wireLabel e b).symm j)
      (trace (E * N.rho q) / trace (N.rho q)).re := by
  let q := pin.symm (e,b)
  let l := (B.wireLabel e b).symm j
  let g := fun a : W.LabelsAt q.1 => if a q.2 = l then W.branchCharge q.1 a else 0
  have hsum := sum_occupied hb q.1 g (by intro a ha; simp [g,ha])
  have hf : trace ((W.item q).E l * N.rho q) / trace (N.rho q) =
      ∑ a : W.LabelsAt q.1, g a := by
    have hs (i : I q.1) : (∑ j, W.E q.1 i j) * N.rho ⟨q.1,i⟩ = N.rho ⟨q.1,i⟩ := by
      rw [(W.item ⟨q.1,i⟩).panel.total]
      exact (N.supports_rho ⟨q.1,i⟩).fixed
    have he := Flow.split (N.ket q.1) (E := W.E q.1)
      (fun i => (W.item ⟨q.1,i⟩).panel.sectors) hs q.2 l
    let R := reduced (N.ket q.1) (Change.Bundle.one (fun _ : I q.1 => D) q.2)
    change trace (W.E q.1 q.2 l * R) / trace R = _
    rw [he,Flow.trace_mass,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a q.2 = l <;> simp [g,ha,branchCharge]
  change _ = (trace ((W.item q).E l * N.rho q) / trace (N.rho q)).re
  rw [hf,← hsum,Complex.re_sum]
  unfold Network.mass
  apply Finset.sum_congr rfl
  intro a _
  have he : (B.branchNetwork f).label e b a = j ↔ a.val q.2 = l := by
    change B.wireLabel e b (a.val q.2) = j ↔ a.val q.2 = (B.wireLabel e b).symm j
    exact (B.wireLabel e b).eq_symm_apply.symm
  by_cases h : a.val q.2 = l
  · rw [ite_eq_left (he.mpr h)]
    unfold g
    split
    · rfl
    · rename_i hn
      exact (hn h).elim
  · rw [ite_eq_right (mt he.mp h)]
    unfold g
    split
    · rename_i hh
      exact (h hh).elim
    · rfl

private theorem branchMass_opposite (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D) (e : C) (j : W.J (headAt pin e)) :
    let q := pin.symm (e,false)
    let q' := pin.symm (e,true)
    let E := (W.item q).E ((B.wireLabel e false).symm j)
    let E' := (W.item q').E ((B.wireLabel e true).symm j)
    trace (E * N.rho q) / trace (N.rho q) =
      trace (E' * N.rho q') / trace (N.rho q') := by
  dsimp only
  have hσ : N.σ (pin.symm (e,false)) = pin.symm (e,true) := by
    rcases wire_orientation (N := N) (pin := pin) h e with ⟨u,h₀,h₁⟩ | ⟨u,h₀,h₁⟩
    · exact (congrArg N.σ h₀.symm).trans h₁
    · rw [← h₁,N.invol]
      exact h₀
  have hl (b : Bool) : HEq j ((B.wireLabel e b).symm j) := by
    have heq : HEq (B.wireLabel e b ((B.wireLabel e b).symm j))
        ((B.wireLabel e b).symm j) := by
      unfold wireLabel
      exact (cast_heq _ _).trans ((B.rename _).on_block _)
    rwa [(B.wireLabel e b).apply_symm_apply] at heq
  have hE := wire_sectors h he e ((hl false).symm.trans (hl true))
  obtain ⟨s,hs,hR⟩ := N.balanced (pin.symm (e,false))
  change ((N.rho (N.σ (pin.symm (e,false)))).submatrix
    (N.e (pin.symm (e,false))) (N.e (pin.symm (e,false))))ᵀ = _ at hR
  rw [he,hσ] at hR
  change (N.rho (pin.symm (e,true)))ᵀ = _ at hR
  symm
  conv_lhs =>
    rw [← Matrix.trace_transpose (A := (W.item (pin.symm (e,true))).E ((B.wireLabel e true).symm j)
      * N.rho (pin.symm (e,true))), ← Matrix.trace_transpose (A := N.rho (pin.symm (e,true)))]
  rw [Matrix.transpose_mul,hE,hR,Matrix.transpose_transpose,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ hs,Matrix.trace_mul_comm]

theorem branchNetwork_balanced (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D) (hb : W.SameBranches f) :
    (B.branchNetwork f).Balanced branchProbability := by
  refine ⟨?_,?_,?_⟩
  · intro a
    exact (Complex.pos_iff.mp (branch_pos a.1 a.2.val ((hb _ _).mpr a.2.property))).1
  · intro v
    have hs := sum_occupied hb v (W.branchCharge v) (fun _ h => h)
    change (∑ a : Occupied W f v, (W.branchCharge v a.val).re) = _
    rw [← Complex.re_sum,hs,branch_charge_total,Complex.one_re]
  · intro e j
    rw [B.branchMass hb,B.branchMass hb]
    exact congrArg Complex.re (B.branchMass_opposite h he e j)

end Plan.Viewed
end Holant.Pauli.Sites.Selection
