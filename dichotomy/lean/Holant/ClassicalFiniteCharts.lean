import Holant.ClassicalFiniteMirror
import Holant.MachineFuseChoices
import Holant.ClassicalGridCapacity

/-!
# Coherent algebraic frames on labelled profiles

Each marked slot gets a frame independent of all other local labels.
At opposite incidences the bases are transposes, and the frames are
complex conjugates. The calibration therefore changes no edge pairing.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

def Enough (M : Menu) (d : ℕ) :=
  ∀ (X G : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
    [AddCommGroup G] (T : Projective X G), Fintype.card X ≤ d →
      ∃ V : Gauge.Rot X, ∃ c : G → ℂ, T.Located M V c

theorem enough (d : ℕ) : ∃ M : Menu, Enough M d := Projective.finite_menu d

end FiniteForm

namespace Sites

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly FiniteForm
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {t : N.Sources} {M : Menu}

namespace Profile

structure Charts (W : N.Profile p) (M : Menu) where
  F : W.Packets
  U : ∀ j i, W.Marked j i → Rot (W.L.T j i)
  c : ∀ j i h, Fin (F j i h).n → ℂ
  found : ∀ j i h, (F j i h).T.Located M (U j i h) (c j i h)

def Charts.reverse {W : N.Profile t.val} (A : W.Charts M) :
    (W.reverse (t := t)).Charts M where
  F := W.reflect (t := t) A.F
  U j i h := FiniteForm.opposite (A.U j i ((W.mirror_mark (t := t) j i).mp h))
  c j i h := A.c j i ((W.mirror_mark (t := t) j i).mp h)
  found j i h := FiniteForm.mirror (A.found j i ((W.mirror_mark (t := t) j i).mp h))

end Profile

namespace Selection

variable (W : N.Selection)

abbrev Charts (M : Menu) := ∀ p, (W.item p).Charts M

def Coherent (A : W.Charts M) : Prop :=
  ∀ t : N.Sources, HEq (A (N.σ t.val)) ((A t.val).reverse (t := t))

theorem align (U : ∀ t : N.Sources, (W.item t.val).Charts M) :
    ∃ A : W.Charts M, W.Coherent A := by
  let L : ∀ q : N.Sources ⊕ N.Sources, (W.item (N.sides q)).Charts M
    | .inl t => U t
    | .inr t => cast (congrArg (fun A => Profile.Charts A M) (W.dual t).symm) ((U t).reverse (t := t))
  let F := Equiv.piCongrLeft (fun p => (W.item p).Charts M) N.sides L
  have hq (q : N.Sources ⊕ N.Sources) : F (N.sides q) = L q :=
    congrFun ((Equiv.piCongrLeft (fun p => (W.item p).Charts M) N.sides).symm_apply_apply L) q
  refine ⟨F,?_⟩
  intro t
  have h1 : F t.val = U t := hq (.inl t)
  have h2 : F (N.σ t.val) = L (.inr t) := hq (.inr t)
  rw [h1,h2]
  exact cast_heq (congrArg (fun A => Profile.Charts A M) (W.dual t).symm) ((U t).reverse (t := t))


theorem calibrate {d : ℕ} (h : Enough M d) (hb : ∀ p, Fintype.card (B p) ≤ d) :
    ∃ A : W.Charts M, W.Coherent A := by
  apply W.align
  intro t
  let F := (W.item t.val).recover
  choose U c w using fun j i e => h _ _ (F j i e).T
    (((W.item t.val).L.slot_le j i).trans (hb t.val))
  exact ⟨F,U,c,w⟩

end Selection
end Sites

end Holant.Pauli

