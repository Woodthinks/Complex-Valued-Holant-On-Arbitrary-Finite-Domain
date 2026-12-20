import Holant.MachineFibreCyclicRouting

/-! Keep the unregistered part of a physical bond relation in the
compact circle. The same numerical rule still reads the other bonds. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Channel.Filtration.Data.BondLayout
open Oracle Oracle.Transfer Oracle.Tour

variable {X I L D : Type} [Field L] {s : Data D} {a b r : ℕ}
  {T : Local X I (s.formalSize a) b r L} {G : Guide (s.formalSize a) b} {x : X}
  (B : BondLayout s a) (A : ActualVisits T G x)
  (edge : FormalEnd s a → FormalEnd s a → Prop) (hit : FormalEnd s a → Prop)
  (keeps : ∀ u v,B.bond u v ↔ edge u v ∧ ¬hit u ∧ ¬hit v)
  (along : ∀ u v,edge u v → (hit u ↔ hit v))

include keeps along in
theorem pure_at_edge (u v : FormalEnd s a) (h : edge u v) :
    B.IsPure u.1 ↔ B.bond u v := by
  rw [B.pure_mate]
  constructor
  · rintro ⟨w,hw⟩
    have no := ((keeps _ _).mp hw).2.1
    exact (keeps u v).mpr ⟨h,no,mt (along u v h).mpr no⟩
  · exact fun g => ⟨v,g⟩

def cyclicRouting
    (sym : ∀ u v,edge u v → edge v u)
    (rule : Guide.Rule (s.formalSize a) b) (rep : G.Representative rule)
    (predict : Guide.Predictable rule (fun z => ∃ t,rule z t))
    (legal : ∀ u v,edge u (formalFlip v) → rule (u,A.label u) (v,A.label v))
    (bond : ∀ u v,A.pure u v ↔ edge u (formalFlip v))
    (keep : ∀ u v,B.bond u v ↔ edge u v ∧ ¬hit u ∧ ¬hit v)
    (stay : ∀ u v,edge u v → (hit u ↔ hit v)) :
    A.CyclicRouting B.layout.purePairing B.layout.pureEmbedding where
  rule := rule
  active z := ∃ t,rule z t
  representative := rep
  predictable := predict
  starting u := by
    let v := End.onWires B.layout.pureEmbedding (B.layout.purePairing.advance u)
    have h := (B.purePairing_match u v).mpr rfl
    exact ⟨_,legal _ _ ((keep _ _).mp h).1⟩
  legal u v h := legal _ _ ((bond u v).mp h)
  carries u v h := by
    rw [B.layout.pureEmbedding_range,B.layout.pureEmbedding_range]
    have g := (bond u v).mp h
    change B.IsPure u.1 ↔ B.IsPure (formalFlip v).1
    exact (B.pure_at_edge edge hit keep stay u _ g).trans
      ((Iff.intro (B.symm _ _) (B.symm _ _)).trans
        (B.pure_at_edge edge hit keep stay _ u (sym _ _ g)).symm)
  next u v := by
    rw [bond,← B.purePairing_match]
    have inside : B.IsPure (End.onWires B.layout.pureEmbedding u).1 :=
      (B.layout.pureEmbedding_range _).mp (Set.mem_range_self u.1)
    exact ⟨fun h => (B.pure_at_edge edge hit keep stay _ _ h).mp inside,
      fun h => ((keep _ _).mp h).1⟩

end Holant.Channel.Filtration.Data.BondLayout
