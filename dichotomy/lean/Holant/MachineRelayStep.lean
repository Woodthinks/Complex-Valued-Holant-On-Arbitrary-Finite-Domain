import Holant.MachineRelayWire
import Holant.MachineRelayDescent

/-!
# Geometric channels of the least propagation graph
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Chart
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}

inductive Passage (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) :
    ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) ℂ → Prop where
  | forward (t : N.Sources) (a : (W.item t.val).Point) :
      Passage W f ⟨t.val,a⟩ ⟨N.σ t.val,Profile.flip t (W.dual t) a⟩
        (Profile.wire t (W.dual t) a)
  | backward (t : N.Sources) (a : (W.item t.val).Point) :
      Passage W f ⟨N.σ t.val,Profile.flip t (W.dual t) a⟩ ⟨t.val,a⟩
        (Profile.wire t (W.dual t) a)ᵀ
  | pair (v : V) (a : W.LabelsAt v) (c : ℂ) (h : Ready (c • W.ketAt f v a))
      (i j : W.Positions v) (b : h.Bond i j) (Q : Paired (c • W.ketAt f v a) i j) :
      Passage W f (W.point v a i) (W.point v a j) Q.W

variable {f : ∀ v, Config (Local I B v) → ℂ} {x y : W.Point}

theorem link_iff : W.link f x y ↔ ∃ M, W.Passage f x y M := by
  constructor
  · rintro (⟨t,a,rfl,rfl⟩|⟨t,a,rfl,rfl⟩|⟨v,a,c,h,i,j,b,rfl,rfl⟩)
    · exact ⟨_,.forward t a⟩
    · exact ⟨_,.backward t a⟩
    obtain ⟨Q⟩ := b.extract
    exact ⟨_,.pair v a c h i j b Q⟩
  rintro ⟨_,e⟩
  cases e with
  | forward t a => exact .inl ⟨t,a,rfl,rfl⟩
  | backward t a => exact .inr (.inl ⟨t,a,rfl,rfl⟩)
  | pair v a c h i j b Q => exact .inr (.inr ⟨v,a,c,h,i,j,b,rfl,rfl⟩)

variable (F : W.Registering) (ha : W.Agrees F)
  [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)
  (avail : ∀ v, Available (N.P v) S (f v))
  {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

include H ha avail in
theorem Passage.relay (b : W.Passage f x y M) (hx : W.hit f x) :
    ∃ Z : Matrix (SpaceAt y) (SpaceAt x) ℂ, M * Z = 1 ∧ Z * M = 1 ∧
      ∀ P, Lines F y P ↔ ∃ T, Lines F x T ∧ P = Relay.pass M Z T := by
  have hw := Oracle.Propagation.least _ _ (W.reachable f H avail) _ _ hx
  cases b with
  | forward t a =>
    have h := Profile.wire_lines (W.dual t) a _ _ (ha t)
    exact ⟨(Profile.wire t (W.dual t) a)ᵀ,h.1,h.2.1,h.2.2.1⟩
  | backward t a =>
    have h := Profile.wire_lines (W.dual t) a _ _ (ha t)
    exact ⟨Profile.wire t (W.dual t) a,h.2.1,h.1,h.2.2.2⟩
  | pair v a c h i j b Q =>
    exact pair_lines F H avail v a h b Q hw

end Holant.Pauli.Sites.Selection
