import Holant.MachineScanPage

/-! Readout of a numbered register in a bounded array. A padded
address contributes the empty-mask copy matrix. -/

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

structure Depicts (π : Place Ω) (ρ : K →+* Ω) (a : BasisMap (B p) Y Ω)
    (L : N.Numbered p) (q : Page d Y K) : Prop where
  count : q.count = Fintype.card L.U.L.I
  copy : (a.pair a).Holds π ρ (L.U.L.gate ∅) q.copy
  cell : ∀ (i : L.U.L.I) (k : Fin d), k.val = L.tag i →
    (a.pair a).Holds π ρ (L.U.L.gate {i}) (q.cell k)

namespace Depicts

omit [∀ p, DecidableEq (B p)] in
theorem index {k : ℕ} (h : k < Fintype.card L.U.L.I) : ∃ i, k = L.tag i := by
  let f : L.U.L.I → Fin (Fintype.card L.U.L.I) := fun i => ⟨L.tag i,L.range i⟩
  have g : Function.Injective f := fun i j e => L.distinct (congrArg Fin.val e)
  obtain ⟨i,e⟩ := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨g,(Fintype.card_fin _).symm⟩ |>.2 ⟨k,h⟩
  exact ⟨i,congrArg Fin.val e.symm⟩

def portion (L : N.Numbered p) (l : List (Fin d)) : Finset L.U.L.I :=
  Finset.univ.filter fun i => ∃ k ∈ l, k.val = L.tag i

omit [∀ p, DecidableEq (B p)] in
theorem in_portion (l : List (Fin d)) (i : L.U.L.I) :
    i ∈ portion L l ↔ ∃ k ∈ l, k.val = L.tag i := by
  simp only [portion,Finset.mem_filter,Finset.mem_univ,true_and]

theorem slot (h : Depicts π ρ a L q) (k : Fin d) :
    (a.pair a).Holds π ρ (L.U.L.gate (portion L [k])) (q.slot k) := by
  rw [Page.slot,h.count]
  split
  · rename_i hk
    obtain ⟨i,e⟩ := index (L := L) hk
    have r : portion L [k] = {i} := by
      ext j
      simp only [in_portion,List.mem_singleton,exists_eq_left,e,Finset.mem_singleton]
      exact ⟨fun x => (L.distinct x).symm,fun x => by rw [x]⟩
    rw [r]
    exact h.cell i k e
  rename_i hk
  have r : portion L [k] = ∅ := by
    ext j
    simp only [in_portion,List.mem_singleton,exists_eq_left,Finset.notMem_empty,iff_false]
    exact fun e => hk (e.symm ▸ L.range j)
  rw [r]
  exact h.copy

theorem mask (h : Depicts π ρ a L q) (l : List (Fin d)) (z : l.Nodup) :
    (a.pair a).Holds π ρ (L.U.L.gate (portion L l)) (q.mask l) := by
  induction l with
  | nil =>
    have e : portion L ([] : List (Fin d)) = ∅ := by
      ext i
      simp [in_portion]
    rw [Page.mask,List.map_nil,List.prod_nil,Matrix.one_mul,e]
    exact h.copy
  | cons k l ih =>
    rw [List.nodup_cons] at z
    have e : portion L (k :: l) = portion L [k] ∪ portion L l := by
      ext i
      simp [in_portion,or_and_right,exists_or]
    have r : Disjoint (portion L [k]) (portion L l) := by
      refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
      obtain ⟨m,f,g⟩ := (in_portion l i).mp h₂
      simp only [in_portion,List.mem_singleton,exists_eq_left] at h₁
      exact z.1 ((Fin.ext (g.trans h₁.symm) : m = k) ▸ f)
    rw [Page.mask,List.map_cons,List.prod_cons,Matrix.mul_assoc,e,
      L.U.L.union L.U.panel.sectors r]
    exact (h.slot k).mul (ih z.2)

end Depicts
end Holant.Pauli.Sites.Scan
