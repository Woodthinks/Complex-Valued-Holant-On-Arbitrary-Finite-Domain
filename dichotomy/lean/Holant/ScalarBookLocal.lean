import Holant.ScalarBookTracePalette
import Holant.ScalarBookBalance
import Holant.ScalarLocalBookBound

/-! An occupied empirical book with unit phases has a uniformly finite
local phase palette, using its doubled physical contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Conditional Assembly Change Cook.Directed
open Channel.Filtration.Local (Directions)
open PhaseFlow
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)

def localBookPalette (L : Set ℂ) (r u d : ℕ) : Set ℂ :=
  let k := (PhaseFlow.Local.degree r u d).choose
  let w := PhaseFlow.Local.width D r u k
  insert 1 (PhaseFlow.Local.palette
    (PhaseFlow.Local.doubledTracePalette d r w (insert 0 L)) r d k w)

omit [Nonempty D] in
theorem finite_localBookPalette {L : Set ℂ} (h : L.Finite) (r u d : ℕ) :
    (localBookPalette (D := D) L r u d).Finite :=
  (PhaseFlow.Local.finite_palette
    (PhaseFlow.Local.finite_doubledTracePalette (h.insert 0) _ _ _) _ _ _ _).insert 1

omit [DecidableEq D] in
theorem occupied_card_le (f : Channel.Filtration.Physical.Input ℂ D I) (v : V) {r u : ℕ}
    (hr : Fintype.card (I v) ≤ r) (hu : Fintype.card D ≤ u) :
    Fintype.card (Occupied W f v) ≤ (u+1)^r := by
  have h₀ : Fintype.card (Occupied W f v) ≤ Fintype.card (W.LabelsAt v) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h₁ : Fintype.card (W.LabelsAt v) ≤ Fintype.card (I v → D) :=
    (family_sectors (fun i => (W.item ⟨v,i⟩).panel.sectors)).bound
  rw [Fintype.card_fun] at h₁
  exact h₀.trans (h₁.trans ((Nat.pow_le_pow_left (hu.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (by omega) hr)))

private theorem occupied_original (v : V) : Nonempty (Occupied W N.ket v) := by
  have ht : ∑ a, Conditional.project (W.E v) (N.ket v) a = N.ket v :=
    superpose _ fun i => by
      change (∑ j,W.E v i j) * N.rho ⟨v,i⟩ = N.rho ⟨v,i⟩
      rw [(W.item ⟨v,i⟩).panel.total]
      exact (N.supports_rho ⟨v,i⟩).fixed
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.trans_ne (N.live v))
  exact ⟨⟨a,(raw_live v a).mp ha⟩⟩

include B in
theorem corrected_book_locally_listed (H : Physical S)
    (w z t : ∀ v, Directions (r.localDirections v))
    (hw : W.FullAt (filteredAt r w)) (hz : ∀ v, r.Corrects (w v) (z v))
    (hc : W.CompleteAt (filteredAt r w)) (v : V)
    {k : Type} [Field k] {ν : Descent.Place k}
    {L : Set ℂ} (book : Book F (r.updated (fun v => r.adjust (w v) (z v)) t) L v)
    (phase : Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v → PhaseFlow.Unit ν)
    (hphase : ∀ a, (phase a).read = book.κ a)
    {r₀ u d : ℕ} (hr : Fintype.card (I v) ≤ r₀) (hd : Fintype.card D ≤ d)
    (hu : Fintype.card (Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v) ≤ u) :
    PhaseFlow.Local.Listed (localBookPalette (D := D) L r₀ u d)
      (fun (e : I v) a => a.val e) phase := by
  let q := fun v => r.adjust (w v) (z v)
  let f := r.updated q t
  let X := Occupied W f v
  obtain ⟨a₀⟩ := occupied_original (W := W) v
  let x₀ : X := ⟨a₀.val,(branches_on A q t H v _).mp a₀.property⟩
  let : Nonempty X := ⟨x₀⟩
  rcases isEmpty_or_nonempty (I v) with hI|hI
  · let _ := hI
    refine ⟨-phase x₀,fun _ _ => 0,fun x => ?_⟩
    have hx : x = x₀ := Subtype.ext (funext (fun e => isEmptyElim e))
    rw [hx,PhaseFlow.Unit.read_neg]
    simp only [PhaseFlow.Unit.read_zero,Finset.prod_const_one,mul_one,
      inv_mul_cancel₀ (PhaseFlow.Unit.nonzero (phase x₀)),localBookPalette]
    exact Set.mem_insert _ _
  let _ := hI
  let a (e : I v) (x : X) := x.val e
  let g : X → (I v → D) → ℂ := fun x => branch v x
  let g₀ : X → (I v → D) → ℂ := book.phaseFree
  have hf : Available (N.P v) S (f v) := (r.phased_available (q v) (t v) H).source
  have hs : ∀ q', SupportOf (marginal I (fun _ => D) f q') (N.active q') := by
    rintro ⟨u,i⟩
    change SupportOf (reduced (r.updated q t u) (Change.Bundle.one (fun _ : I u => D) i)) _
    rw [Toral.updated,r.rotatedInput_rho (q u) (t u) H]
    exact r.expanded_support (q u) i
  have ha (e : I v) : Function.Surjective (a e) := by
    intro j
    obtain ⟨x,hx,hne⟩ := W.branch_at_label hs v e j
    exact ⟨⟨x,hne⟩,hx⟩
  have hui (x : X) (i : I v) : ∃ c : ℂ, c ≠ 0 ∧
      reduced (g x) (Change.Bundle.one (fun _ : I v => D) i) = c • W.E v i (a i x) := by
    obtain ⟨c,hh,he⟩ := conditional_uniform A x.val H hw hz hc t i x.property
    exact ⟨c,hh.ne',he⟩
  have hh (x : X) : g x = (phase x).read • g₀ x := by
    rw [hphase]
    exact book.project_eq_phase_smul x
  let B₀ := PhaseFlow.Local.doubleBranches a (W.E v) (f v) g
    (fun e j => (W.item ⟨v,e⟩).panel.sectors.adj j) (fun _ => rfl)
    (branch_live v) hui
  have Hf : ∀ b, Available (fun e => if b then (N.P v e).dual else N.P v e)
      S (PhaseFlow.Local.adjointCopy (f v) b) := by
    rintro (_|_)
    · exact hf
    · exact Available.adjoint_tensor (N.P v) hf
  let k₀ := (PhaseFlow.Local.degree r₀ u d).choose
  let w₀ := PhaseFlow.Local.width D r₀ u k₀
  let M := PhaseFlow.Local.doubledTracePalette d r₀ w₀ (insert 0 L)
  have hlisted := local_listed_of_doubled_traces
    (s := fun e => ⟨v,e⟩) a phase B₀ H (PhaseFlow.Local.double_tied (N.P v)) Hf ha
    (PhaseFlow.Local.double_phases g phase g₀ hh) hr hu
    (fun e => (W.item ⟨v,e⟩).size.trans hd) (M := M)
    (fun Ω _ _ _ hΩ edge y _ => PhaseFlow.Local.trace_mem_doubledTracePalette
      (fun e => B.U ⟨v,e⟩) (fun e => B.iso ⟨v,e⟩) g₀ edge y
      (B.spin_phaseFree_mem v book) hd hr hΩ)
  obtain ⟨c,l,h⟩ := hlisted
  exact ⟨c,l,fun x => Set.mem_insert_of_mem _ (h x)⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
