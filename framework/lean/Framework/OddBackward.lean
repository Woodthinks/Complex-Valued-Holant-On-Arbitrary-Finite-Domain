import Framework.OddReverse
import Framework.FillGeneral

/-! For a general target instance first remove implicit identities. There are precisely two rejection tests on the remaining diagram. In the accepted case the free cycles and the sign components give separate factors. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Plans SignLayer

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R] [DecidableEq Q]
variable (F : Alphabet D) (p : ℕ) (e : Index (Option D) R ≃ Q)

theorem route (G : Instance (target F p e)) :
    ∃ (v m n : ℕ) (A : Wiring (target F p e).arity (Fin v) (Fin m) Empty),
      v ≤ G.vertices ∧ m+n ≤ G.edges ∧
      (¬ correct F p e A → Holant.partition G=0) ∧
      (correct F p e A → ∃ H : Instance F, H.size ≤ v+m ∧
        Holant.partition G=(Fintype.card Q : ℂ)^n *
          ((2:ℂ)^components (wiring (view F p e A)) * Holant.partition H)) :=
  Filling.route F (blanks p F.degree) e G

theorem backward (G : Instance (target F p e)) :
    Holant.partition G=0 ∨ ∃ (H : Instance F) (n c : ℕ),
      H.size ≤ G.size ∧ n+c ≤ G.size ∧
        Holant.partition G=(Fintype.card Q : ℂ)^n * ((2:ℂ)^c * Holant.partition H) :=
  Filling.backward F (blanks p F.degree) e G

end Holant.Framework.OddLift
