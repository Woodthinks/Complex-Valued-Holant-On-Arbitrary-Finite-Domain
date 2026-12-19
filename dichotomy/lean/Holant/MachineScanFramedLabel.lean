import Holant.MachineScanFramedObserve
import Holant.MachineScanLabelTrial
import Holant.MachineScanLabelSpin

/-! The residue label probe receives the projected support in the
chosen spin coordinates and transports it to the actual input. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.Images
open Channel.Filtration Channel.Filtration.ReplayOp Descent
open Conditional Replay Slot Change Assembly Filtration.Spectra Slot.Array MatchedSpace
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {α C D V k K : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype V] [Field k] [Field K] [Algebra K k]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] {N : Sites S I (fun _ => D)}
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v,I v) → Placement α D D}
  {n : ℕ} {Z : Set ℂ} {π : Place k} {W : N.Scan} {v : V} {t : I v}
  {x y : (I v → D) → π.A} {c : ℂ}
  {P : Matrix D D k} {p : ℕ} [CharP k p]
  {T : W.selection.LabelsAt v → Matrix (I v → D) (I v → D) k}

theorem supports_in_chart (H : Physical S) (hf : N.Prepared f n Z)
    (checked : W.selection.Scanned A R) (ha : N.Observes f n Z A R)
    (good : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Mass.scan n Z))
    (frame : I v → View ℂ D) (unitary : ∀ j,(frame j).Isometry)
    (hc : star c * c = 1)
    (hx : π.A.subtype ∘ x = (View.portProduct frame).g.val *ᵥ (c • f v))
    (hy : π.A.subtype ∘ y = star ((View.portProduct frame).g.val *ᵥ (c • f v)))
    (large : Fintype.card D < p)
    (hp : Along π (Controlled.conj (frame t).g (N.active ⟨v,t⟩)) P)
    (u : ∀ a, Along π (Controlled.conj (View.portProduct frame).g (family (W.selection.E v) a)) (T a)) :
    ∃ Q, Images.Scan (fun a => flat (readOne (Local I (fun _ => D) v) t) (T a *ᵥ (π.reduce ∘ x))) P Q ∧
      ∃ S : Name (branchSupport (W.selection.E v) (f v) t) → Matrix D D k,
        (∀ i, Along π (Controlled.conj (frame t).g (named (branchSupport
          (W.selection.E v) (f v) t) i)) (S i)) ∧ Enumerates Q S := by
  have he (i : I v) := (checked ⟨v,i⟩).1.sectors
  have hs (i : I v) : SupportOf (reduced (f v) (Change.Bundle.one (Local I (fun _ => D) v) i))
      (∑ j, W.selection.E v i j) := (checked ⟨v,i⟩).1.total.symm ▸ hf.supports v i
  have hb := (family_sectors he).bound.trans (hf.volume v)
  have hm := Mass.marginal_in H he (fun i => (checked ⟨v,i⟩).1.gate) hs
    (hf.available v) (hf.spectra v) (fun i => hf.width ⟨v,i⟩) hb (hf.arity v)
  let M := branchSupport (W.selection.E v) (f v) t
  let e := readOne (Local I (fun _ => D) v) t
  let z := View.portProduct frame
  let z' := View.portProduct fun j : Other t => frame j.val
  have ex (a : W.selection.LabelsAt v) :
      ∃ N₀, Along π (Controlled.conj (frame t).g (M a)) N₀ ∧
        Images.Range (flat e (T a *ᵥ (π.reduce ∘ x))) N₀ := by
    have regular := (hm a t).regular (G := Filtration.ReplayOp.Good π)
      (fun z hz => good z (Or.inl (Or.inr hz)))
    let X := flat e (family (W.selection.E v) a *ᵥ f v)
    have phase : flat e (family (W.selection.E v) a *ᵥ (c • f v)) = c • X := by
      rw [Matrix.mulVec_smul]
      rfl
    have gram : flat e (family (W.selection.E v) a *ᵥ (c • f v)) *
        (flat e (family (W.selection.E v) a *ᵥ (c • f v)))ᴴ = X * Xᴴ := by
      rw [phase,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        mul_comm c (star c),hc,one_smul]
    exact Images.project_range_in_view e ((family_sectors he).adj a) z (frame t) z'
      (View.portProduct_isometry _ unitary) (unitary t)
      (View.portProduct_isometry _ fun j => unitary j.val) (View.portProduct_split frame t)
      (u a) hx hy (gram.symm ▸ regular) (gram.symm ▸ powerAt_support (reduced_psd _ _))
  choose Q q support using ex
  have E := (checked.labels H hf ha v t).1
  let g := Controlled.conj (frame t).g
  have sum : ∑ j, g (named M j) = g (N.active ⟨v,t⟩) := by
    simp only [g,M,Controlled.conj,Matrix.sum_mul,Matrix.mul_sum,← E.total]
  have j : ∀ a, g (M a) = 0 ∨ ∃ i, g (M a) = g (named M i) := by
    intro a
    by_cases h : M a = 0
    · simp [g,h,Controlled.conj]
    · exact .inr ⟨⟨Set.rangeFactorization M a,h⟩,rfl⟩
  change Along π (g (N.active ⟨v,t⟩)) P at hp
  rw [← sum] at hp
  obtain ⟨s,descend⟩ := Images.sectors large ((unitary t).sectors E.sectors) j
    (fun i => (named_exists i).imp fun _ h => congrArg g h.symm) q hp support
  exact ⟨Q,s,descend⟩

end Holant.Pauli.Sites.Scan
