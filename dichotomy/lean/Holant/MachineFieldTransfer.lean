import Holant.MachineFieldModel
import Holant.MachineTimeout
import Holant.MachineReconstruct

/-!
# From finite fields to the exact bit model

The solver need be certified only at admissible primes. The simulator
times out on the rest. Neither the list of exceptions nor a membership
test for it is part of the reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Residues Encoding CRT

variable {D : Type} [DecidableEq D] [Fintype D] {F : Alphabet D}
variable (T : Model F) (good : Instance F → ℕ → Prop)

def Sparse : Prop :=
  ∃ b : Bound, ∀ G : Instance F, 0 < G.vertices →
    ∃ bad : Finset ℕ, bad.card ≤ b.eval G.size ∧
      ∀ p : ℕ, p.Prime → p ∉ bad → good G p

def permitted (G : Instance F) (p : ℕ) : Prop :=
  good G p ∧ (exceptional T).natAbs < p

abbrev Sample := {v : Positive F × CRT.Prime // permitted T good v.1.val v.2.val}

variable {T good}

omit [Fintype D] in
theorem Sparse.permitted (h : Sparse good) (T : Model F) :
    Sparse (Modular.permitted T good) := by
  obtain ⟨b,h⟩ := h
  let m := (exceptional T).natAbs + 1
  refine ⟨b.plus (.const m),fun G hg => ?_⟩
  obtain ⟨s,hs,r⟩ := h G hg
  refine ⟨s ∪ Finset.range m,?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range]
    exact (Nat.add_le_add_right hs _).trans (by simpa using b.le_plus (.const m) G.size)
  · intro p hp e
    simp only [Finset.mem_union,Finset.mem_range,not_or] at e
    exact ⟨r p hp e.1, Nat.le_of_not_lt e.2⟩

theorem sample (h : Uniform T good) (i : T.Index) :
    InFP (fun y : Sample T good => atPrime positiveInput y.val)
      (fun y => unary (T.coefficient (T.residue y.val.1.val) i y.val.2.val)) := by
  let G := fun y : Sample T good => y.val.1.val
  let p := fun y : Sample T good => y.val.2.val
  let : ∀ y, Fact (p y).Prime := fun y => ⟨y.val.2.property⟩
  have hs (y) : Squarefree (reduced T (p y)) :=
    good_reduction T (fun hp => Nat.not_le_of_lt y.property.2 (Nat.le_of_dvd
      (Int.natAbs_pos.mpr (exceptional_ne T)) hp))
  apply Computes.inFP
  exact coefficient (G := G) (p := p) h hs (.first _ _) (.second _ _)
    (fun y => y.val.1.property) (fun y => y.property.1) i

theorem Uniform.easy (h : Uniform T good) (r : Sparse good) : Easy F := by
  obtain ⟨b,hb⟩ := r.permitted T
  choose g hg he using fun i => (sample h i).total (ok := OracleFree) (ε := false)
  let code := fun (x : Positive F) (p : ℕ) => push (positiveInput x) (unary p)
  apply CRT.easy T (fun i x p => (g i (code x p)).length) b
  · intro i
    exact (Unary.length ((hg i).pullback (atPrime positiveInput))).binary
  · intro x
    obtain ⟨s,hs,k⟩ := hb x.val x.property
    refine ⟨s,hs,fun p hp e i => ?_⟩
    have t := he i (⟨(x,⟨p,hp⟩),k p hp e⟩ : Sample T good)
    exact (congrArg List.length t).trans List.length_replicate

end Holant.Oracle.Modular
