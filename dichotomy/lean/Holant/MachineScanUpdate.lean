import Holant.MachineScanAddresses

/-! Correctness of the reset and the factor update of one page. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Scan

open Matrix Channel Cook.Directed Oracle.Chart
open scoped MatrixOrder ComplexOrder Kronecker Classical

open Conditional Replay Slot Change Assembly Filtration.Spectra
open Slot.Array MatchedSpace Descent Oracle.Chart.Transfer

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}


variable {d : ℕ} {p : Σ v, I v} {K Ω Y : Type} [Field K] [Field Ω]
  [Fintype Y] [DecidableEq Y] {π : Place Ω} {ρ : K →+* Ω}
  {a : BasisMap (B p) Y Ω} {L : N.Numbered p} {q : Page d Y K}

namespace Depicts

variable {M : Matrix (Y × Y) (Y × Y) K}

theorem whole (h : Fintype.card L.U.L.I = 1)
    (c : (a.pair a).Holds π ρ (Register.control L.U.E L.U.E) M) :
    Depicts π ρ a L (Page.whole (d := d) M) := by
  refine ⟨h.symm,?_,fun i _ _ => ?_⟩
  · rw [Grid.empty]
    exact c
  have t : ({i} : Finset L.U.L.I) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_singleton,h])
  rw [t,L.U.L.whole]
  exact c.whole

theorem initial (h : Fintype.card L.U.L.I = 1) (r : Fintype.card L.U.J = 1)
    (c : (a.pair a).Holds π ρ (N.active p ⊗ₖ N.active p) M) :
    Depicts π ρ a L (Page.whole (d := d) M) := by
  apply whole h
  obtain ⟨j,b⟩ := Fintype.card_eq_one_iff.mp r
  have a : (Finset.univ : Finset L.U.J) = {j} := by
    ext k
    simp [b k]
  rw [← L.U.panel.total,a,Finset.sum_singleton] at c
  rw [Register.control,a,Finset.sum_singleton]
  exact c

variable [DecidableEq D] [Nonempty D]

theorem reset (H : Physical S) {J : Type} [Fintype J] {E : J → Channel.Op (B p)}
    (hr : RegisterAt A (R p) S (N.position p) (N.active p) E)
    (ht : A.double (R p) (flipGate (Equiv.prodComm (B p) (B p))))
    (c : (a.pair a).Holds π ρ (Register.control E E) M) :
    Depicts π ρ a (Numbered.atomic H (R := R) hr ht) (Page.whole (d := d) M) :=
  whole (Fintype.card_unit) c

omit [DecidableEq D] [Nonempty D] in
theorem split (h : Depicts π ρ a L q) {i : L.U.L.I} {k : Fin d} (e : k.val = L.tag i)
    (s : L.U.Screened A R) (U : Grid.Cut L.U.L i)
    (hu : U.nextGrid.Ready (Grid.allowed (N.position p) S A (R p)))
    (hs : U.nextGrid.cost < L.U.L.cost)
    (c : (a.pair a).Holds π ρ (U.nextGrid.gate {none}) M) :
    Depicts π ρ a (L.factor s U hu hs) (q.split k M) := by
  refine ⟨?_,?_,?_⟩
  · change q.count + 1 = Fintype.card (added i)
    rw [h.count,added_card]
  · change (a.pair a).Holds π ρ (U.nextGrid.gate ∅) q.copy
    rw [Grid.empty,← L.U.L.empty]
    exact h.copy
  intro x j
  change j.val = childTag i L.tag x → (a.pair a).Holds π ρ (U.nextGrid.gate {x})
    ((q.split k M).cell j)
  change added i at x
  rcases x with _|(_|x) <;> simp only [childTag,Page.split] <;> intro l
  · rw [ite_eq_left (Fin.ext (l.trans e.symm))]
    exact c
  · have ne : j ≠ k := fun y => (L.range i).ne (e.symm.trans ((congrArg Fin.val y.symm).trans l))
    rw [ite_eq_right ne,ite_eq_left (l.trans h.count.symm)]
    have b := U.nextGrid.paired L.U.panel.sectors none (some none) (by exact nofun)
    have joined := (congrArg (U.nextGrid.gate {none} * ·) U.joined.symm).trans b
    exact joined ▸ c.mul (h.cell i k e)
  have g : x.val ≠ i := by simpa only [Finset.mem_compl,Finset.mem_singleton] using x.property
  have ne : j ≠ k := fun y => g (L.distinct (l.symm.trans ((congrArg Fin.val y).trans e)))
  have n : j.val ≠ q.count := by rw [l,h.count]; exact (L.range _).ne
  rw [ite_eq_right ne,ite_eq_right n]
  exact (U.preserved x).symm ▸ h.cell x.val j l

end Depicts
end Holant.Pauli.Sites.Scan
