import Holant.MachineScanSweep
import Holant.MachineScanUpdate

/-! A page and its transpose realize the two numbered profiles on a
physical edge. Updating both pages agrees with a geometric replacement. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer.BasisMap
variable {D E Ω : Type} [Fintype D] [Fintype E] [Field Ω]
  [DecidableEq D] [DecidableEq E]

theorem pair_dual (a : BasisMap D E Ω) : (a.pair a).dual = a.dual.pair a.dual := by
  cases a
  rfl

end Holant.Oracle.Chart.Transfer.BasisMap

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open scoped Classical
open Conditional Replay Slot

variable {C D W E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  [Fintype W] [Fintype E] [DecidableEq D] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : W → Type}
  [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]
  {N : Sites S I (fun _ => D)} {π : Descent.Place Ω} {ρ : K →+* Ω}
  {n : ℕ} {a : BasisMap D E Ω} {s : N.Sources}
  {B : N.Numbered s.val} {q : Page n E K}

namespace Depicts

omit [DecidableEq D] in
private theorem gate_reverse (he : N.e s.val = Equiv.refl D) (m : Finset B.U.L.I) :
    (B.reverse (t := s)).U.L.gate m = (B.U.L.gate m)ᵀ := by
  calc
    _ = mirror ((N.e s.val).prodCongr (N.e s.val)) (B.U.L.gate m) :=
      B.U.L.gate_turn (e := N.e s.val) (fun _ => rfl) m
    _ = _ := by rw [he]; rfl

theorem reverse (h : Depicts π ρ a B q) (he : N.e s.val = Equiv.refl D) :
    Depicts π ρ a.dual (B.reverse (t := s)) q.dual := by
  refine ⟨h.count,?_,?_⟩
  · change (a.dual.pair a.dual).Holds π ρ ((B.reverse (t := s)).U.L.gate ∅) q.copyᵀ
    rw [← BasisMap.pair_dual]
    exact (gate_reverse (B := B) he ∅).symm ▸ h.copy.transpose
  · intro i k hk
    let j : B.U.L.I := i
    change (a.dual.pair a.dual).Holds π ρ ((B.reverse (t := s)).U.L.gate {j}) (q.cell k)ᵀ
    rw [← BasisMap.pair_dual]
    exact (gate_reverse (B := B) he {j}).symm ▸ (h.cell i k hk).transpose

theorem forward (h : Depicts π ρ a.dual (B.reverse (t := s)) q) (he : N.e s.val = Equiv.refl D) :
    Depicts π ρ a B q.dual := by
  have gate (m : Finset B.U.L.I) : ((B.reverse (t := s)).U.L.gate m)ᵀ = B.U.L.gate m :=
    (congrArg Matrix.transpose (gate_reverse (B := B) he m)).trans (Matrix.transpose_transpose _)
  have basis : (a.dual.pair a.dual).dual = a.pair a := by rw [← BasisMap.pair_dual]; rfl
  refine ⟨h.count,?_,?_⟩
  · exact basis ▸ gate ∅ ▸ h.copy.transpose
  · intro j k hk
    let i : (B.reverse (t := s)).U.L.I := j
    exact basis ▸ gate {j} ▸ (h.cell i k hk).transpose

end Depicts

variable {a : (Σ w, I w) → BasisMap D E Ω} {U V : N.Scan}
  {old : (Σ w, I w) → Page n E K} {k : N.Numbered s.val} {updated : Page n E K}

theorem replay_on_source
    (h : ∀ i, Depicts π ρ (a i) (U.slot i) (old i))
    (move : U.Replaces V s.val k) (new : Depicts π ρ (a s.val) k updated)
    (coordinates : a (N.σ s.val) = (a s.val).dual) (physical : N.e s.val = Equiv.refl D) :
    ∀ i, Depicts π ρ (a i) (V.slot i)
      (Page.replace (J := fun _ : Unit => Σ w, I w) (K := fun _ => K) (x := ())
        old s.val (N.σ s.val) updated i) := by
  intro i
  by_cases hi : i = s.val
  · subst i
    simpa only [Page.replace,ite_true,move.here] using new
  by_cases hj : i = N.σ s.val
  · subst i
    rw [Page.replace,ite_eq_right hi,ite_eq_left rfl,V.dual,move.here,coordinates]
    exact new.reverse physical
  rw [Page.replace,ite_eq_right hi,ite_eq_right hj,move.rest i hi hj]
  exact h i

theorem replay_on_target {k : N.Numbered (N.σ s.val)}
    (h : ∀ i, Depicts π ρ (a i) (U.slot i) (old i))
    (move : U.Replaces V (N.σ s.val) k) (new : Depicts π ρ (a (N.σ s.val)) k updated)
    (coordinates : a (N.σ s.val) = (a s.val).dual) (physical : N.e s.val = Equiv.refl D) :
    ∀ i, Depicts π ρ (a i) (V.slot i)
      (Page.replace (J := fun _ : Unit => Σ w, I w) (K := fun _ => K) (x := ())
        old (N.σ s.val) s.val updated i) := by
  intro i
  by_cases hi : i = N.σ s.val
  · subst i
    simpa only [Page.replace,ite_true,move.here] using new
  by_cases hj : i = s.val
  · subst i
    rw [Page.replace,ite_eq_right hi,ite_eq_left rfl]
    have r : Depicts π ρ (a s.val).dual ((V.slot s.val).reverse (t := s)) updated := by
      rw [← coordinates,← V.dual,move.here]
      exact new
    exact r.forward physical
  have hr := move.rest i hi
  rw [N.invol] at hr
  rw [Page.replace,ite_eq_right hi,ite_eq_right hj,hr hj]
  exact h i

/-- Replay a proposal without separately choosing which end of its edge
was used to issue it. Both orientations use the same paired basis. -/
theorem replay_at {p : Σ w, I w} {k : N.Numbered p}
    (h : ∀ i, Depicts π ρ (a i) (U.slot i) (old i)) (move : U.Replaces V p k)
    (new : Depicts π ρ (a p) k updated)
    (coordinates : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D) :
    ∀ i, Depicts π ρ (a i) (V.slot i)
      (Page.replace (J := fun _ : Unit => Σ w, I w) (K := fun _ => K) (x := ())
        old p (N.σ p) updated i) := by
  by_cases he : N.source p
  · exact replay_on_source (s := ⟨p,he⟩) h move new (coordinates p) (physical p)
  let b : N.Sources := ⟨N.σ p,(N.opposite p).mpr he⟩
  have eq : N.σ b.val = p := N.invol p
  obtain ⟨m,n⟩ : ∃ (m : N.Numbered (N.σ b.val)), U.Replaces V (N.σ b.val) m ∧
      Depicts π ρ (a (N.σ b.val)) m updated := by rw [eq]; exact ⟨k,move,new⟩
  have ht := replay_on_target (s := b) h n.1 n.2 (coordinates b.val) (physical b.val)
  rw [eq] at ht
  exact ht

end Holant.Pauli.Sites.Scan
