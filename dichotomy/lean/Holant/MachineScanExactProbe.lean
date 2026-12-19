import Holant.MachineScanExactRound
import Holant.MachineScanLabelTrial
import Holant.MachineScanTrial

/-! The score and page formulas of the arithmetic trial give the local
certificate consumed by the global priority scan. Invalid padded addresses
leave the page unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open scoped Classical
open Conditional Replay Slot Change Assembly Filtration.Spectra
open Slot.Array MatchedSpace Descent

variable {α C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D} {n : ℕ} {Z : Set ℂ}
  {π : Place Ω} {ρ : K →+* Ω} {a : (Σ v, I v) → BasisMap D E Ω} {b d : ℕ}
  {W : N.Scan} {q : Pages I E K d} {T : Layout N b d} {L : W.Ledger A R f}
  (H : Physical S) (ha : N.Observes f n Z A R) (h : W.selection.Scanned A R)

def CutRead.invalid (p : Query I b d) (old : Page d E K)
    (absent : ∀ (j : (W.slot p.1).U.L.I) (m : Finset (Fin b × Fin d)),
      p.2 = some (T.label W (p := p.1) j,m) → (⟨p.1.2,j⟩ : W.selection.Positions p.1.1) ∈ T.mask W p.1.1 m) :
    CutRead H ha h π ρ a L T p where
  proposal := ⟨false,p.1,N.σ p.1,old⟩
  incidence := rfl
  partner := rfl
  enabled := ⟨nofun,fun ⟨j,m,e,ht,_⟩ => (ht (absent j m e)).elim⟩
  output := fun j m e ht _ _ => (ht (absent j m e)).elim

variable {v : V} {t : I v} {i : (W.slot ⟨v,t⟩).U.L.I} (m : Finset (Fin b × Fin d))
  (ht : (⟨t,i⟩ : W.selection.Positions v) ∉ T.mask W v m)

abbrev trialEntry := L v t i (T.mask W v m) ht

omit [DecidableEq D] in
private theorem same_address {i' : (W.slot ⟨v,t⟩).U.L.I} {m' : Finset (Fin b × Fin d)}
    (e : some (T.label W (p := ⟨v,t⟩) i,m) = some (T.label W (p := ⟨v,t⟩) i',m')) :
    i = i' ∧ m = m' := by
  obtain ⟨label,mask⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨(W.slot ⟨v,t⟩).distinct (congrArg Fin.val label),mask⟩

/-- At a valid cut address, dispatch the actual numerical command and
certify its output using the exchange projector from `Entry.run`. -/
def CutRead.of_trial (depict : Depicts π ρ (a ⟨v,t⟩) (W.slot ⟨v,t⟩) (q ⟨v,t⟩))
    (M : Page.Copy E K)
    (w : ((a ⟨v,t⟩).pair (a ⟨v,t⟩)).Holds π ρ (Center.exchangeGate (trialEntry m ht (L := L)).M) M)
    (square : ((a ⟨v,t⟩).pair (a ⟨v,t⟩)).Holds π ρ
      (Register.control (block (trialEntry m ht (L := L)).M) (block (trialEntry m ht (L := L)).M)) (M * M))
    (grow : Fintype.card (W.slot ⟨v,t⟩).U.J < (trialEntry m ht (L := L)).M.n ↔ (q ⟨v,t⟩).copy ≠ M * M)
    (strict : (trialEntry m ht (L := L)).Strict ↔
      (q ⟨v,t⟩).copy ≠ M * M ∨ signal (q ⟨v,t⟩).copy ((q ⟨v,t⟩).cell (T.label W i)) M ≠ 0) :
    CutRead H ha h π ρ a L T (⟨v,t⟩,some (T.label W i,m)) := by
  let k := T.label W (p := ⟨v,t⟩) i
  let r := Page.cutProposal (K := fun _ : Unit => K) (J := fun _ => Σ v, I v)
    (fun _ => q ⟨v,t⟩) (fun _ => ⟨v,t⟩) (fun _ => N.σ ⟨v,t⟩) (fun _ => k) (fun _ => M) ()
  refine ⟨r,rfl,rfl,?_,?_⟩
  · have live : k.val < (q ⟨v,t⟩).count := by rw [depict.count]; exact (W.slot ⟨v,t⟩).range i
    change (decide (k.val < (q ⟨v,t⟩).count ∧
      ((q ⟨v,t⟩).copy ≠ M * M ∨ signal (q ⟨v,t⟩).copy ((q ⟨v,t⟩).cell k) M ≠ 0)) = true) ↔ _
    simp only [decide_eq_true_eq,live,true_and]
    refine ⟨fun g => ⟨i,m,rfl,ht,strict.mpr g⟩,?_⟩
    rintro ⟨j,m',e,hm,g⟩
    obtain ⟨rfl,rfl⟩ := same_address m e
    exact strict.mp g
  · intro j m' eq hv replacement next
    obtain ⟨rfl,rfl⟩ := same_address m eq
    exact (trialEntry m ht (L := L)).cut_page H ha h depict rfl next w square grow

end Holant.Pauli.Sites.Scan
