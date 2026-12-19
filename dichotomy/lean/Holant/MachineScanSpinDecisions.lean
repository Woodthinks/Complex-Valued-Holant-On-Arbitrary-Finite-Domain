import Holant.MachineScanStrict
import Holant.ChannelFlagSpin

/-! The stopping tests use the original geometric register sizes and
split scores even though the compared matrices are read in a chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Channel.Filtration.ReplayOp
open Matrix Pauli
open scoped Classical Kronecker

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {E : J → Channel.Op X}
  {u : View ℂ X}

omit [Fintype J] in
theorem View.Isometry.sectors (hu : u.Isometry) (h : Conditional.Sectors E) :
    Conditional.Sectors (fun j => Controlled.conj u.g (E j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [hu.change,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,h.adj,Matrix.mul_assoc]
  · intro i
    rw [← Controlled.conj_mul,h.idem]
  · intro i j hi
    rw [← Controlled.conj_mul,h.orth i j hi]
    simp [Controlled.conj]
  · intro i he
    apply h.live i
    have eq := congrArg (fun M : Channel.Op X => u.g.inv * M * u.g.val) he
    have rest : E i * u.g.inv * u.g.val = 0 := by
      simpa only [Controlled.conj,← Matrix.mul_assoc,u.g.inv_val,Matrix.one_mul,
        Matrix.mul_zero,Matrix.zero_mul] using eq
    simpa only [Matrix.mul_assoc,u.g.inv_val,Matrix.mul_one] using rest

theorem View.control_change (u : View ℂ X) (F : J → Channel.Op X) :
    Controlled.conj (u.pair u).g (Register.control F F) =
      Register.control (fun j => Controlled.conj u.g (F j)) (fun j => Controlled.conj u.g (F j)) := by
  have moves (j : J) := u.product u (F j) (F j)
  unfold Register.control
  simp only [Controlled.conj,Matrix.mul_sum,Matrix.sum_mul] at moves ⊢
  exact Finset.sum_congr rfl (fun j _ => moves j)

end Holant.Channel.Filtration.ReplayOp

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Slot Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Classical

variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [Field K] {v : Place K}
  {p : ℕ} [CharP K p] {E : J → Channel.Op X} {L : Slot.Grid E} {i : L.I}
  {C G T : Matrix (X × X) (X × X) K}

theorem lower_in_view (hp : Fintype.card X ^ 2 < p)
    (h : Conditional.Sectors E) (u : Slot.Grid.Cut L i) (a : View ℂ (X × X))
    (c₀ : Along v (Controlled.conj a.g (L.gate ∅)) C)
    (c₁ : Along v (Controlled.conj a.g (L.gate {i})) G)
    (c₂ : Along v (Controlled.conj a.g (u.nextGrid.gate {none})) T) :
    u.nextGrid.cost < L.cost ↔ signal C G T ≠ 0 := by
  have eq := ((c₀.trace_pair.sub c₂.trace_pair).sub (c₂.mul c₁).trace_pair).add c₁.trace_pair
  change Scalar v
    (signal (Controlled.conj a.g (L.gate ∅)) (Controlled.conj a.g (L.gate {i}))
      (Controlled.conj a.g (u.nextGrid.gate {none}))) (signal C G T) at eq
  rw [show signal (Controlled.conj a.g (L.gate ∅)) (Controlled.conj a.g (L.gate {i}))
      (Controlled.conj a.g (u.nextGrid.gate {none})) = signal (L.gate ∅) (L.gate {i}) (u.nextGrid.gate {none}) from
    signal_move a.g.inv_val _ _ _] at eq
  unfold signal at eq
  erw [Grid.Score.reading u h] at eq
  rw [Grid.Score.drop,signal,eq.number]
  let n := Grid.Score.count u.nextGrid none (some none)
  have hn : n < p := (Grid.Score.bound u.nextGrid none (some none) h).trans_lt hp
  constructor
  · intro nz z
    exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((CharP.cast_eq_zero_iff K p n).mp z))
  · intro nz z
    exact nz (by rw [z,Nat.cast_zero])

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart.Transfer Channel.Filtration Channel.Filtration.ReplayOp Descent
open Conditional Replay Slot Change Assembly Filtration.Spectra Slot.Array MatchedSpace
open scoped Classical

variable {α C D V K : Type} [Fintype C] [DecidableEq C] [Fintype D] [Fintype V] [Field K]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v,Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p,Placement α D (B p)} {W : N.Scan}
  {v : V} {t : I v} {i : (W.slot ⟨v,t⟩).U.L.I}
  {s : Finset (W.selection.Positions v)} {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}
  {π : Place K} {p : ℕ} [CharP K p]
  {Q T U : Matrix (B ⟨v,t⟩ × B ⟨v,t⟩) (B ⟨v,t⟩ × B ⟨v,t⟩) K}

theorem more_iff_in_view [DecidableEq D] [Nonempty D] {n : ℕ} {Z : Set ℂ}
    (H : Physical S) (hf : N.Prepared f n Z) (h : W.selection.Scanned A R)
    (ha : N.Observes f n Z A R) (hp : Fintype.card (B ⟨v,t⟩) < p)
    (a : View ℂ (B ⟨v,t⟩)) (iso : a.Isometry)
    (hq : Along π (Controlled.conj (a.pair a).g ((W.slot ⟨v,t⟩).U.L.gate ∅)) Q)
    (ht : Along π (Controlled.conj (a.pair a).g
      (Register.control (named (branchSupport (W.selection.E v) (f v) t))
        (named (branchSupport (W.selection.E v) (f v) t)))) T) :
    W.More f ⟨v,t⟩ ↔ Q ≠ T := by
  obtain ⟨g,z⟩ := h.labels H hf ha v t
  let k := (W.slot ⟨v,t⟩).U.panel
  rw [Grid.empty,a.control_change] at hq
  rw [a.control_change] at ht
  constructor
  · exact fun u => number_changed hp (iso.sectors k.sectors) hq (iso.sectors g.sectors) ht (ne_of_lt u)
  intro neq
  refine z.elim id ?_
  intro sat
  have r (i : Name (branchSupport (W.selection.E v) (f v) t)) :
      ∃ j, named (branchSupport (W.selection.E v) (f v) t) i = (W.slot ⟨v,t⟩).U.E j := by
    obtain ⟨b,e⟩ := named_exists i
    refine ⟨b t,e.symm.trans (sat b ?_)⟩
    intro m
    have s := powerAt_support (reduced_psd (project (W.selection.E v) (f v) b)
      (Change.Bundle.one (Local I B v) t))
    have zero := s.kernel 1 (by
      rw [m,Matrix.mul_one]
      have u : unfoldAt (0 : Config (Local I B v) → ℂ) (Change.Bundle.one (Local I B v) t)
          (Change.Bundle.view (Local I B v) (Other t)) rfl = 0 := rfl
      rw [reduced,u,Matrix.zero_mul])
    rw [Matrix.mul_one] at zero
    exact named_live i (e.symm.trans zero)
  obtain ⟨σ,gσ⟩ := complete_register g.sectors k.sectors (g.total.trans k.total.symm) r
  exact (neq (same_copy ht hq σ (fun j => congrArg (Controlled.conj a.g) (gσ j))).symm).elim

theorem Entry.increases_in_view (E : W.Entry A R f v t i s ht) (hp : Fintype.card (B ⟨v,t⟩) < p)
    (a : View ℂ (B ⟨v,t⟩)) (ha : a.Isometry)
    (hq : Along π (Controlled.conj (a.pair a).g ((W.slot ⟨v,t⟩).U.L.gate ∅)) Q)
    (hu : Along π (Controlled.conj (a.pair a).g (Register.control (block E.M) (block E.M))) U) :
    Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ↔ Q ≠ U := by
  rw [Grid.empty,a.control_change] at hq
  rw [a.control_change] at hu
  constructor
  · intro grow
    exact number_changed hp (ha.sectors (W.slot ⟨v,t⟩).U.panel.sectors) hq
      (ha.sectors E.labeled.sectors) hu (by simpa using grow.ne)
  · intro z
    refine E.result.elim id ?_
    rintro ⟨e,he,_⟩
    exact (z (same_copy hu hq e (fun j => congrArg (Controlled.conj a.g) (he j).symm)).symm).elim

theorem Entry.strict_in_view (E : W.Entry A R f v t i s ht)
    (hp : Fintype.card (B ⟨v,t⟩) < p) (hr : Fintype.card (B ⟨v,t⟩)^2 < p)
    (a : View ℂ (B ⟨v,t⟩)) (ha : a.Isometry)
    (hq : Along π (Controlled.conj (a.pair a).g ((W.slot ⟨v,t⟩).U.L.gate ∅)) Q)
    (ht' : Along π (Controlled.conj (a.pair a).g ((W.slot ⟨v,t⟩).U.L.gate {i})) T)
    (hu : Along π (Controlled.conj (a.pair a).g (Center.exchangeGate E.M)) U)
    (hw : Along π (Controlled.conj (a.pair a).g (Register.control (block E.M) (block E.M))) (U * U)) :
    E.Strict ↔ Q ≠ U * U ∨ signal Q T U ≠ 0 := by
  rw [← E.increases_in_view hp a ha hq hw]
  rcases E.result with h|⟨e,he,u,_⟩
  · exact iff_of_true (.inl h) (.inl h)
  have q := Fintype.card_congr e
  rw [Fintype.card_fin] at q
  rw [or_iff_right (not_lt_of_ge q.le),E.proper e he u]
  rw [← Grid.split_gate i E.M e u] at hu
  exact lower_in_view hr (W.slot ⟨v,t⟩).U.panel.sectors (Grid.splitter i E.M e u) (a.pair a) hq ht' hu

end Holant.Pauli.Sites.Scan
