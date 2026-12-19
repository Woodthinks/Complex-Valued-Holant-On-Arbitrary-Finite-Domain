import Holant.ClassicalScanMove

/-!
# Choosing a first strict query using only input ordinals
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}

namespace Scan

open Slot.Array MatchedSpace

variable [DecidableEq D] [Nonempty D] {W : N.Scan}
    (H : Physical S) (hf : N.Prepared f n Z) (ha : N.Observes f n Z A R)
    (h : W.selection.Scanned A R)


variable {b d : ℕ} (T : Layout N b d)

def First {X : Type} (key : X → ℕ) (test : X → Prop) (x : X) : Prop :=
  test x ∧ ∀ y, test y → key x ≤ key y

theorem first {X : Type} (key : X → ℕ) {test : X → Prop} (hp : ∃ x, test x) :
    ∃ x, First key test x := by
  have he : ∃ n, ∃ x, test x ∧ key x = n := by
    obtain ⟨x,hx⟩ := hp
    exact ⟨key x,x,hx,rfl⟩
  obtain ⟨x,hx,hk⟩ := Nat.find_spec he
  exact ⟨x,hx,fun y hy => hk.trans_le (Nat.find_min' he ⟨y,hy,rfl⟩)⟩

def LabelStep (H : Physical S) (ha : N.Observes f n Z A R) (T : Layout N b d)
    (W W' : N.Scan) : Prop :=
  ∃ p, First (fun p => T.priority (p,none)) (W.More f) p ∧
    ∃ hr : RegisterAt A (R p) S (N.position p) (N.active p)
      (named (branchSupport (W.selection.E p.1) (f p.1) p.2)),
      W.Replaces W' p (Numbered.atomic H (R := R) hr (ha.full p))

def CutStep (H : Physical S) (ha : N.Observes f n Z A R) (h : W.selection.Scanned A R)
    (T : Layout N b d) (L : W.Ledger A R f) (W' : N.Scan) : Prop :=
  ∃ q, First T.priority (Active L T) q ∧
    ∃ (i : (W.slot q.1).U.L.I) (m : Finset (Fin b × Fin d)),
      q.2 = some (T.label W (p := q.1) i,m) ∧
      ∃ ht K, (L q.1.1 q.1.2 i (T.mask W q.1.1 m) ht).NewSlot H ha h K ∧
        W.Replaces W' q.1 K

include H hf ha h in
theorem round :
    (∃ W' : N.Scan, W'.selection.Scanned A R ∧ LabelStep H ha T W W') ∨
    ((∀ p, ¬ W.More f p) ∧ W.selection.FullAt f ∧
      ∃ L : W.Ledger A R f,
      ((∀ q, ¬ Active L T q) ∧ W.selection.CompleteAt f) ∨
      ∃ W' : N.Scan, W'.selection.Scanned A R ∧ CutStep H ha h T L W') := by
  by_cases e : ∃ p, W.More f p
  · obtain ⟨⟨v,t⟩,he⟩ := first (fun p => T.priority (p,none)) e
    let p : Σ v, I v := ⟨v,t⟩
    have hr := (h.labels H hf ha v t).1
    let K := Numbered.atomic H (R := R) hr (ha.full p)
    have hk : K.U.Screened A R := Profile.atomic_screened H (R := R) hr (ha.full p)
    have hc : K.U.cost < (W.slot p).U.cost := Profile.cost_lt (.inl he.1)
    obtain ⟨W',hw',hm⟩ := update ha h K hk hc
    exact .inl ⟨W',hw',p,he,hr,hm⟩
  have hn := not_exists.mp e
  have hs : W.selection.FullAt f :=
    fun v t => (h.labels H hf ha v t).2.resolve_left (hn ⟨v,t⟩)
  obtain ⟨L⟩ := ledger H hf ha h hs
  refine .inr ⟨hn,hs,L,?_⟩
  by_cases g : ∃ q, Active L T q
  · obtain ⟨q,hq⟩ := first T.priority g
    obtain ⟨i,m,he,ht,hx⟩ := hq.1
    obtain ⟨K,W',hw',hk,hp⟩ := Entry.advance H ha h _ hx
    exact .inr ⟨W',hw',q,hq,i,m,he,ht,K,hk,hp⟩
  have hid := not_exists.mp g
  exact .inl ⟨hid,complete_of_idle hs L T hid⟩

end Scan
end Sites

end Holant.Pauli

