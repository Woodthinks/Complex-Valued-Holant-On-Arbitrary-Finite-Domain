import Holant.ClassicalPeriodEstimate

/-! Controlled paths may run between different formal cuts. The
intermediate controls remain independent, with incompatible sectors
removed by physical contraction. When the final cut returns to the
initial one, the resulting display is an input to the periodic-cut
construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Holant.Cook.Directed Conditional Display
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D X J K L : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {U V W : Placement C D X} {P : J → Op X} {Q : K → Op X} {R : L → Op X}

structure OpenRows (S : Set (Gate G D)) (U V : Placement C D X)
    (P : J → Op X) (Q : K → Op X) where
  labels : Type
  space : Type
  [fin : Fintype labels]
  [dec : DecidableEq labels]
  [finite : Fintype space]
  [eq : DecidableEq space]
  control : Placement C D space
  sectors : labels → Op space
  code : Code S control sectors
  maps : labels → Map X X
  physical : Available S control sectors V.dual U maps
  a : labels → J
  b : labels → K
  transfer : ∀ i, maps i ≠ 0 → ∃ M p, Step (P (a i)) (Q (b i)) M (maps i) p

attribute [instance] OpenRows.fin OpenRows.dec OpenRows.finite OpenRows.eq

namespace OpenRows

variable (F : OpenRows S U V P Q) (T : OpenRows S V W Q R)

def relation (a : J) (b : K) (M : Map X X) : Prop :=
  ∃ i, F.a i = a ∧ F.b i = b ∧ F.maps i = M ∧ M ≠ 0

def Total : Prop :=
  (∀ a, ∃ b M, F.relation a b M) ∧ (∀ b, ∃ a M, F.relation a b M)

omit [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem comparable {a a' : J} {b b' : K} {M M' : Map X X}
    (h : F.relation a b M) (h' : F.relation a' b' M') : Both S U V M M' := by
  obtain ⟨i,_,_,hi,_⟩ := h
  obtain ⟨j,_,_,hj,_⟩ := h'
  exact ⟨F.space,F.labels,inferInstance,inferInstance,inferInstance,inferInstance,
    F.control,F.sectors,F.maps,F.code,F.physical,i,j,hi,hj⟩

theorem pure_agrees (H : Pauli.Physical S) {a : J} {b b' : K}
    {M M' : Map X X} {A A' : Op X} {p : Prop}
    (h : F.relation a b M) (h' : F.relation a b' M')
    (hp : 1 < (P a).rank) (k : Step (P a) (Q b) A M True)
    (k' : Step (P a) (Q b') A' M' p) : p := by
  by_contra he
  rw [propext (iff_false_intro he)] at k'
  exact Both.contradiction H (F.comparable h h') k k' hp

omit [DecidableEq D] [Nonempty D] in
theorem compatible (hQ : Sectors Q) {i : F.labels} {j : T.labels}
    (h : F.maps i * T.maps j ≠ 0) : F.b i = T.a j := by
  obtain ⟨_,_,ha⟩ := F.transfer i (left_ne_zero_of_mul h)
  obtain ⟨_,_,hb⟩ := T.transfer j (right_ne_zero_of_mul h)
  by_contra he
  apply h
  calc
    _ = (F.maps i * Y (Q (F.b i))) * (Y (Q (T.a j)) * T.maps j) := by
      rw [last_anchor ha,hb.anchor]
    _ = 0 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (Y _),anchor_orth (hQ.orth _ _ he),
        Matrix.zero_mul,Matrix.mul_zero]

def append (H : Pauli.Physical S) (hQ : Sectors Q) : OpenRows S U W P R where
  labels := T.labels × F.labels
  space := T.space × F.space
  control := T.control.pair F.control
  sectors := Display.prod T.sectors F.sectors
  code := T.code.pair F.code
  maps z := F.maps z.2 * T.maps z.1
  physical := Route.compose H T.code F.code T.physical
    ((show Available S F.control F.sectors V.dual U F.maps from F.physical))
  a z := F.a z.2
  b z := T.b z.1
  transfer z hn := by
    obtain ⟨_,_,a⟩ := F.transfer z.2 (left_ne_zero_of_mul hn)
    obtain ⟨_,_,b⟩ := T.transfer z.1 (right_ne_zero_of_mul hn)
    rw [F.compatible T hQ hn] at a
    exact ⟨_,_,a.comp b⟩

theorem append_relation (H : Pauli.Physical S) (hQ : Sectors Q)
    {a : J} {c : L} {M : Map X X} :
    (F.append T H hQ).relation a c M ↔
      ∃ b B C, F.relation a b B ∧ T.relation b c C ∧ M = B*C := by
  constructor
  · rintro ⟨⟨j,i⟩,rfl,rfl,rfl,hm⟩
    have hz := F.compatible T hQ hm
    exact ⟨F.b i,F.maps i,T.maps j,⟨i,rfl,rfl,rfl,left_ne_zero_of_mul hm⟩,
      ⟨j,hz.symm,rfl,rfl,right_ne_zero_of_mul hm⟩,rfl⟩
  rintro ⟨b,_,_,⟨i,hi,rfl,rfl,hn⟩,⟨j,hj,hc,rfl,hm⟩,rfl⟩
  obtain ⟨_,_,p⟩ := F.transfer i hn
  obtain ⟨_,_,q⟩ := T.transfer j hm
  rw [hj] at q
  exact ⟨(j,i),hi,hc,rfl,map_live (p.comp q)⟩

theorem append_total (H : Pauli.Physical S) (hQ : Sectors Q)
    (hF : F.Total) (hT : T.Total) : (F.append T H hQ).Total := by
  constructor
  · intro a
    obtain ⟨b,B,hb⟩ := hF.1 a
    obtain ⟨c,C,hc⟩ := hT.1 b
    exact ⟨c,B*C,(F.append_relation T H hQ).mpr ⟨b,B,C,hb,hc,rfl⟩⟩
  intro c
  obtain ⟨b,C,hc⟩ := hT.2 c
  obtain ⟨a,B,hb⟩ := hF.2 b
  exact ⟨a,B*C,(F.append_relation T H hQ).mpr ⟨b,B,C,hb,hc,rfl⟩⟩

def close (F : OpenRows S U U P P) : Rows S U P F.relation where
  labels := F.labels
  space := F.space
  W := F.control
  E := F.sectors
  code := F.code
  maps := F.maps
  physical := F.physical
  a := F.a
  b := F.b
  transfer := by
    rintro a b A ⟨i,rfl,rfl,rfl,h⟩
    exact F.transfer i h
  source i h := ⟨i,rfl,rfl,rfl,h⟩
  onto := by
    rintro a b A ⟨i,ha,hb,hM,_⟩
    exact ⟨i,ha,hb,hM⟩

end OpenRows
end Holant.Pauli.Route
